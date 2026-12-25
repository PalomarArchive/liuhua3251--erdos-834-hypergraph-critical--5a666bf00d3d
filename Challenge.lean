module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Erdos834HypergraphCritical (statement)

Statement of Erdős Problem 834, Part (ii) (Erdős–Lovász 1975; resolved by Li 2025):
there exists a 3-uniform hypergraph `H` on `Fin n` with chromatic number 3 that is both
edge-critical and vertex-critical for 2-colorability and has minimum vertex degree at least 7.

The `Finset` hypergraph definitions and the theorem `Erdos834.erdos_834.parts.ii` below match
`FormalConjectures/ErdosProblems/834.lean` and `Hypergraph/Finite.lean` verbatim.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

def hypergraphDegree (H : Finset (Finset V)) (v : V) : ℕ := #{e ∈ H | v ∈ e}

end Finset

namespace Erdos834

theorem erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  sorry

end Erdos834
