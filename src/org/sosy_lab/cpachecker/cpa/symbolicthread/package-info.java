// SPDX-License-Identifier: Apache-2.0
/**
 * Experimental exact, bounded thread-modular symbolic execution under sequential consistency. Local
 * CFA states consume immutable write and synchronization effects. Effects retain their source
 * constraints and stable event identities; composing them checks a common symbolic order and the
 * latest-write condition for every read. No predicate abstraction or refinement is used.
 */
package org.sosy_lab.cpachecker.cpa.symbolicthread;
