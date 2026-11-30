import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2
-- Credit: @Ankur-Deka

/-!
Same seam as the sibling reduction R3.H1.R1 of the `NumberField` family: the theta-asymptotic
condition on `E.LFunction` is the Mellin-transform form of the functional equation underlying
the meromorphic continuation, which is the modularity theorem for `K = ℚ` (Wiles / Taylor-Wiles /
Breuil-Conrad-Diamond-Taylor) and far less settled for a proper number field extension. H1
covers `K = ℚ`; H2 covers every other number field; neither covers the other.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1

open Topology Filter Asymptotics Set

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ), (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧
      ∀ r : ℝ, (θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
        =O[𝓝[>] 0] (fun x ↦ x ^ r)

def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ), (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧
      ∀ r : ℝ, (θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
        =O[𝓝[>] 0] (fun x ↦ x ^ r)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h : Module.finrank ℚ K = 1
  · exact h1 K E h
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1
