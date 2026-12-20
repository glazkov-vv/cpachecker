#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise both guarded CPA joins and concrete replay with two lock acquisitions per worker."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from check_symbolic import PRELUDE, ROOT

BODY = """
pthread_mutex_t m;
int x;
void *worker(void *p) {
  pthread_mutex_lock(&m);
  pthread_mutex_unlock(&m);
  pthread_mutex_lock(&m);
  x=1;
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t a,b;
  pthread_create(&a,0,worker,0);
  pthread_create(&b,0,worker,0);
  pthread_join(a,0);
  pthread_join(b,0);
  if (x != 1) __VERIFIER_error();
  return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True, help='fresh output directory')
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    for name, condition, expected in [('unsafe', '==', 'FALSE'), ('safe', '!=', 'TRUE')]:
        source = output / (name + '.c')
        source.write_text(PRELUDE + BODY.replace('!=', condition))
        folder = output / name
        subprocess.run([sys.executable, str(ROOT / 'scripts/symbolic-bnb.py'), str(source),
                        '--output', str(folder), '--merge-after-lock', '--merge-publications',
                        '--cpu', '40s', '--machine', 'Linux32', '--crosscheck'], check=True)
        rows = json.loads((folder / 'results.json').read_text())
        if rows[-1]['verdict'] != expected or not rows[0]['requested']:
            raise RuntimeError(f'{name} did not refine to {expected}')
        for field in ('lock_merges', 'publication_merges'):
            if not any(row[field] for row in rows):
                raise RuntimeError(f'{name} did not exercise {field}')


if __name__ == '__main__':
    main()
