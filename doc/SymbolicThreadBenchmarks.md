# Symbolic thread analysis compared with CPALockator and CBMC

**20 December 2026 • 71 inputs • 355 primary runs • 18 follow-ups**

Both symbolic modes matched the expected result on **eight inputs that raw CBMC left unresolved**. Three were finite pthread variants where CBMC exhausted its CPU budget. Five were small pointer-publication regressions where CBMC rejected concurrent pointer handling. Stock CPALockator in conservative mode returned UNKNOWN on all eight.

The result changes substantially on the **37 unmodified SV-Benchmarks inputs**. Neither symbolic mode completed any of those with a definitive verdict. Stock conservative CPALockator reported 15 TRUE results, including 14 driver cases with modeling warnings. CBMC returned three definitive answers. The other 34 inputs in the comparison are adapted harnesses and project tests. The sample deliberately emphasizes difficult cases and cannot establish a general ranking.

[Reproduction instructions](../test/programs/symbolic-effects/comparison/README.md) · [Results with CPU, wall and analysis times](../test/programs/symbolic-effects/comparison/results.csv) · [Follow-up measurements](../test/programs/symbolic-effects/comparison/followup.csv) · [Algorithm and limitations](SymbolicThread.md)

## Where CBMC did not finish or declined the input

| CBMC outcome | Inputs | Exact matched | CEGAR matched | Conservative stock matched |
|---|---:|---:|---:|---:|
| CPU limit | 8 | 3 | 3 | 0 |
| Concurrent pointer rejection | 18 | 5 | 5 | 1 |
| Failed unwinding assertions only | 17 | 0 | 0 | 14 |
| Total unresolved | 43 | 8 | 8 | 15 |

* On `03_incdec`, exact BnB took 13.28 CPU seconds and CEGAR took 29.73. A separate raw CBMC run at a 180-second limit returned TRUE after 165.32 CPU seconds. The original 60-second run timed out. Changing the mutex to the scalar protocol reverses this result. CBMC finishes in 1.14 seconds and both symbolic modes time out.
* On `01b_inc-three`, both symbolic modes proved safety. On `mutant-three`, both produced a witness for the missing increment. CBMC timed out on both. All three analyzers struggled with the three-worker `03_incdec` and the four longer triangular programs.
* The pointer cases are `publication_safe`, `publication_bug`, `two_targets_safe`, `two_targets_bug` and `target_guard_correlation`. An example is a worker publishing a pointer to x before storing 7 in x. A reader can see the pointer and still read 0. Reversing the writer’s operations rules out that observation under sequential consistency. CBMC’s diagnostic was “pointer handling for concurrency is unsound”. The comparison measures support for these patterns.
* On the original LDV cases the symbolic modes report unsupported operations, including dynamic mutex initialization and aggregate layouts. The three static-mutex variants run successfully with both CBMC and the symbolic modes. On the GPIO tasks the symbolic modes encounter an unsupported array layout. The unrestricted NVRAM tasks time out. CBMC still reaches the bound on all 17 bound-only inputs at unwind 64, in either the NVRAM access loops or the external allocation helper.

## Overall outcomes

| Configuration | TRUE | FALSE or raw alarm | UNKNOWN | CPU limit | Pointer rejection | Unwind only |
|---|---:|---:|---:|---:|---:|---:|
| CBMC | 18 | 10 | 0 | 8 | 18 | 17 |
| Stock CPALockator, raw | 21 | 44 | 2 | 4 | 0 | 0 |
| Stock CPALockator, conservative | 21 | 0 | 47 | 3 | 0 | 0 |
| Exact symbolic BnB | 19 | 11 | 28 | 13 | 0 | 0 |
| Symbolic BnB with CEGAR | 19 | 11 | 28 | 13 | 0 | 0 |

Of the 44 raw alarms, 22 occur on expected bugs and 22 on expected-safe programs. The stock configuration disables counterexample checking. Conservative mode was run independently with `cpa.reportFalseAsUnknown=true`. No raw alarm is counted as a validated witness. The two symbolic modes agree on the cases where both finished. CEGAR proves `29_three` while exact exploration times out. Exact proves `guarded-write` while CEGAR times out.

## How to read the tables

Each cell gives a result and **whole-process CPU seconds**, including startup. T and F denote TRUE and FALSE, U means UNKNOWN, and TL records a CPU timeout. P means CBMC stopped with its concurrent-pointer diagnostic. B means it failed only unwinding assertions. In the raw stock column A denotes a FALSE alarm on an expected bug and FA a FALSE alarm on an expected-safe input. The expected column applies to the actual input used by all tools.

The CSV also includes wall time, maximum resident memory, exit code, CPAchecker’s internal analysis time when printed, completed CEGAR passes, warnings and input hashes. Short driver names below map to the full names in the CSV. A timeout is censored at the budget. A fast P, B or U does not resolve the property.

### Method and caveats

* Each configuration received the same preprocessed bytes for a case. All target Linux32 and reachability of `reach_error` under the tools’ concurrent program models. The raw CBMC binary used i386, SC, unwinding assertions and `--no-standard-checks` to focus on the program assertion. Bounds were 5 for prepared, stress and memory cases, 24 for triangular and 16 otherwise. The original NVRAM read/write bug failed the program assertion as well as two unwinding assertions. Its F records the reachable assertion failure.
* The stock checkout was `ldv-klever/cpachecker` at `71c9c3d7d7`, running `predicateAnalysis-threadmodular-refinement` with the SV-COMP reachability specification. All CPA runs used MathSAT and bitvector encoding. The symbolic checkout used the same base with the code ported from `8b2ac5d41e`. After the main runs, commit `dc743f1189` included formatting and compiler fixes that made two IdentityHashMap declarations and the existing zero limit of String.split explicit. The final build repeated `03_incdec` and the two publication cases in both modes with the same verdicts.
* Exact uses the indexed joint SMT encoding and event-versioned BnB memory. CEGAR uses the same encoding, a batch of four rejected candidates, persistent blocks of eight local steps and incremental CELL catalogues. Both cap local steps at 128, events at 512, threads at 8 and local states at 20,000. The camera, GPIO and NVRAM cases allow 5,000 steps and 10,000 events and turn off solver reuse. Exact replay verifies symbolic error candidates. An incomplete symbolic exploration cannot establish safety.
* Each process had 60 CPU seconds, with 150 for the two restricted NVRAM inputs. A wall watchdog of three times the CPU budget never fired. Resource checks and process accounting can slightly exceed a limit. One measurement per cell ran on an AMD Ryzen 7 5800H under Linux with affinity to four logical CPUs. Processes, builds and tests overlapped and some shared cores. Use the results for verdicts and large differences. Small timing differences are uncertain.
* Stock runs logged a warning about bounded slice assignments. Driver logs also report ignored inline assembly and indirect calls, including the initialization callback. The symbolic driver frontend also warns about ignored assembly. These are tool-reported outcomes under their respective models. They do not certify the full drivers. The restricted NVRAM cases assume two successful allocations and a 0 or 1 bound on a shared input used for both count and ioctl.
* The directly copied inputs consist of 11 LDV race harnesses, one Linux camera driver, 18 pthread driver cases, one queue and six triangular tasks. The [preparation script](../test/programs/symbolic-effects/comparison/prepare.py) and [input manifest](../test/programs/symbolic-effects/comparison/tasks.json) identify every original and adaptation.

## Complete comparison

### Prepared pthread cases and controls

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `01b_inc` | T | T 1.97 | FA 10.00 | U 5.92 | T 7.03 | T 8.85 |
| `02_inc_cas` | T | T 0.23 | FA 10.81 | U 5.64 | T 11.45 | T 18.49 |
| `03_incdec` | T | TL 60.77 | FA 10.95 | U 6.41 | T 13.28 | T 29.73 |
| `28_buggy_simple_loop1_vf` | F | F 0.25 | A 12.03 | U 6.20 | F 7.14 | F 8.20 |
| `29_conditionals_vs` | T | T 0.12 | T 10.31 | T 6.37 | T 12.46 | T 6.62 |
| `31_simple_loop5_vs` | T | T 24.07 | FA 10.83 | U 5.80 | T 9.59 | T 21.31 |
| `45_monabsex1_vs` | T | T 0.10 | FA 11.00 | U 6.54 | T 6.50 | T 6.28 |
| `46_monabsex2_vs` | T | T 0.11 | FA 11.93 | U 7.61 | T 7.88 | T 14.49 |
| `43_NetBSD_sysmon_power_sliced` | T | T 43.41 | FA 14.56 | U 10.28 | TL 60.73 | TL 60.61 |
| `stateful01-1` | F | F 20.33 | A 10.92 | U 8.19 | F 7.88 | F 11.22 |
| `stateful01-2` | T | T 33.13 | FA 10.28 | U 7.58 | T 6.94 | T 10.81 |
| `29_three` | T | T 0.20 | T 13.00 | T 9.65 | TL 61.05 | T 9.86 |
| `29_bug` | F | F 0.17 | A 10.58 | U 6.35 | F 8.20 | F 15.55 |
| `mutant` | F | F 57.38 | A 10.48 | U 5.89 | F 8.94 | F 16.68 |
| `03_incdec-scalar` | T | T 1.14 | FA 12.96 | U 6.18 | TL 61.22 | TL 60.54 |

### Three-worker variants

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `01b_inc-three` | T | TL 59.92 | FA 13.57 | U 9.47 | T 34.09 | T 31.39 |
| `03_incdec-three` | T | TL 60.35 | FA 14.92 | U 12.11 | TL 60.85 | TL 60.89 |
| `mutant-three` | F | TL 60.33 | A 8.96 | U 9.99 | F 27.14 | F 28.34 |

### Shared-pointer regression tests

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `publication_safe` | T | P 0.29 | FA 8.40 | U 8.28 | T 9.43 | T 9.36 |
| `publication_bug` | F | P 0.23 | A 8.42 | U 7.67 | F 9.20 | F 10.15 |
| `two_targets_safe` | T | P 0.32 | FA 7.23 | U 6.40 | T 9.61 | T 8.59 |
| `two_targets_bug` | F | P 0.36 | A 8.63 | U 6.23 | F 10.08 | F 7.96 |
| `field_safe` | T | T 0.40 | T 8.13 | T 7.43 | T 8.04 | T 8.12 |
| `field_bug` | F | F 0.35 | A 7.74 | U 7.93 | F 8.70 | F 6.81 |
| `stale_alias_safe` | T | T 0.25 | FA 8.11 | U 7.37 | T 7.52 | T 8.43 |
| `target_guard_correlation` | T | P 0.23 | FA 9.47 | U 7.25 | T 8.72 | T 8.98 |
| `atomic_alias` | T | T 0.20 | FA 8.32 | U 7.16 | T 7.48 | T 7.69 |
| `argument_safe` | T | T 0.27 | FA 9.26 | U 8.22 | T 8.49 | T 10.07 |
| `argument_bug` | F | F 0.38 | A 9.20 | U 7.85 | F 8.26 | F 10.34 |

### Original LDV race harnesses

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `race-1_1-join` | T | P 0.38 | T 13.25 | T 7.55 | U 11.77 | U 8.57 |
| `race-1_2-join` | F | P 0.46 | A 15.86 | U 8.99 | U 14.18 | U 10.92 |
| `race-1_3-join` | F | P 0.40 | A 14.44 | U 8.73 | U 10.57 | U 10.00 |
| `race-2_1-container_of` | T | P 0.35 | FA 13.98 | U 7.85 | U 10.67 | U 10.23 |
| `race-2_2-container_of` | F | P 0.23 | A 13.04 | U 7.80 | U 10.39 | U 10.29 |
| `race-2_3-container_of` | F | P 0.29 | A 14.72 | U 8.80 | U 11.46 | U 11.20 |
| `race-2_4-container_of` | F | P 0.36 | A 13.31 | U 9.34 | U 11.25 | U 12.48 |
| `race-2_5-container_of` | F | P 0.30 | A 12.65 | U 8.43 | U 11.32 | U 11.84 |
| `race-3_1-container_of-global` | T | P 0.31 | FA 12.42 | U 8.10 | U 11.66 | U 10.95 |
| `race-3_2-container_of-global` | F | P 0.30 | A 10.58 | U 8.73 | U 9.41 | U 10.74 |
| `race-4_1-thread_local_vars` | T | P 0.37 | U 13.70 | U 10.01 | U 10.85 | U 12.52 |

### Original Linux camera driver

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `cafe_ccic` | T | P 3.62 | TL 61.88 | U 42.62 | U 21.62 | U 18.05 |

### Original NVRAM and GPIO drivers

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `nvram_unlocked_ioctl_write_nvram` | T | B 1.52 | T 22.44 | T 15.90 | TL 60.96 | TL 61.29 |
| `read_nvram_nvram_unlocked_ioctl` | T | B 1.48 | T 21.62 | T 15.89 | TL 60.62 | TL 60.94 |
| `read_nvram_write_nvram` | F | F 3.05 | A 31.77 | U 21.83 | TL 61.02 | TL 61.08 |
| `gpio-change/configure` | T | B 0.92 | T 28.89 | T 17.60 | U 15.30 | U 15.70 |
| `gpio-change/current` | F | B 1.00 | TL 61.29 | TL 60.65 | U 15.12 | U 14.60 |
| `gpio-change/get` | T | B 1.47 | T 35.38 | T 21.37 | U 16.77 | U 14.75 |
| `gpio-change/set` | F | B 1.69 | TL 60.88 | TL 61.74 | U 17.17 | U 14.93 |
| `gpio-configure/current` | T | B 1.65 | T 38.32 | T 23.18 | U 15.45 | U 16.22 |
| `gpio-configure/get` | T | B 1.38 | T 25.02 | T 20.29 | U 16.81 | U 15.10 |
| `gpio-configure/set` | T | B 1.30 | T 30.26 | T 23.57 | U 14.73 | U 14.05 |
| `gpio-current/get` | T | B 1.65 | T 23.53 | T 26.52 | U 16.51 | U 15.40 |
| `gpio-current/set` | F | B 1.50 | TL 61.08 | TL 62.21 | U 13.21 | U 15.28 |
| `gpio-get/set` | T | B 1.35 | T 22.61 | T 36.07 | U 19.05 | U 13.53 |
| `gpio-open/change` | T | B 1.12 | T 28.63 | T 35.16 | U 17.17 | U 17.96 |
| `gpio-open/configure` | T | B 0.99 | T 26.69 | T 30.25 | U 19.71 | U 16.68 |
| `gpio-open/current` | T | B 0.96 | T 26.20 | T 23.22 | U 17.98 | U 16.39 |
| `gpio-open/get` | T | B 1.08 | T 29.99 | T 24.11 | U 17.82 | U 16.51 |
| `gpio-open/set` | T | B 1.15 | T 40.70 | T 23.99 | U 18.32 | U 16.24 |

### Original work-stealing queue

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `workstealqueue_mutex-2` | T | P 0.61 | U 15.78 | U 11.92 | U 9.61 | U 8.93 |

### Original triangular cases

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `triangular-1` | T | T 23.94 | FA 9.21 | U 14.55 | TL 60.54 | TL 60.83 |
| `triangular-2` | F | F 4.95 | A 8.90 | U 15.85 | TL 60.46 | TL 60.82 |
| `triangular-longer-1` | T | TL 60.09 | FA 9.13 | U 15.33 | TL 60.57 | TL 60.72 |
| `triangular-longer-2` | F | TL 60.20 | A 9.26 | U 14.72 | TL 60.76 | TL 60.70 |
| `triangular-longest-1` | T | TL 59.98 | FA 8.66 | U 15.37 | TL 60.62 | TL 60.90 |
| `triangular-longest-2` | F | TL 59.95 | A 9.63 | U 15.13 | TL 60.90 | TL 60.64 |

### LDV with a static mutex and unused join result removed

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `race-1_1-join-static` | T | T 0.78 | T 10.70 | T 16.43 | T 8.61 | T 10.07 |
| `race-1_2-join-static` | F | F 0.63 | A 13.16 | U 12.90 | F 10.41 | F 11.46 |
| `race-1_3-join-static` | F | F 0.63 | A 12.03 | U 12.94 | F 9.97 | F 10.85 |

### NVRAM with additional assumptions

| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |
|---|:---:|---:|---:|---:|---:|---:|
| `guarded-write` | T | T 1.69 | T 27.44 | T 23.34 | T 98.89 | TL 151.95 |
| `guarded-read` | T | T 1.70 | T 21.78 | T 22.50 | T 86.77 | T 134.23 |
