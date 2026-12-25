# Erdos834HypergraphCritical

A Lean 4 (`v4.36.0`) formalization of **Erdős Problem 834, Part (ii)** (Erdős–Lovász 1975; resolved by Ruiliang Li 2025, [arXiv:2512.24850](https://arxiv.org/abs/2512.24850)), prepared for the [Palomar Registry](https://palomar-registry.org/).

## Main Theorem

```lean
theorem Erdos834.erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v
```

The witness `H` is Li's explicit 3-uniform hypergraph on `Fin 9` with 22 edges (vertex 0 has degree 10 and vertices 1–8 each have degree 7, so minimum degree is 7).

## Proof Overview

- `Challenge.lean`: verbatim `Finset` hypergraph definitions and target statement `Erdos834.erdos_834.parts.ii` (matching `FormalConjectures/ErdosProblems/834.lean`).
- `Erdos834HypergraphCritical/Hypergraph.lean`: constructs `H` on `Fin 9` and proves 3-uniformity, minimum degree `≥ 7`, 3-colorability (explicit coloring), non-2-colorability (kernel `decide` over all `2^8 = 256` normalized Boolean 2-colorings, zero `native_decide`), edge-criticality (22 explicit 2-coloring bitmask certificates), and vertex-criticality (deduced from minimum degree `≥ 7` and edge-criticality).
- `Solution.lean`: restates the verbatim `Finset` definitions and proves `Erdos834.erdos_834.parts.ii` from `Erdos834HypergraphCritical.Internal`.
- `comparator.json`: Comparator specification for `Erdos834.erdos_834.parts.ii` with standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml`: Palomar v0.4 metadata.

## Verification

```bash
python3 scripts/check-lean-sources.py
palomar-kit check --full
```
