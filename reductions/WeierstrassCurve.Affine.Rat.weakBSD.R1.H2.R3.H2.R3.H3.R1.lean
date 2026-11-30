import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3
-- Credit: @Ankur-Deka

/-!
The target already assumes `E` has no full rational 2-torsion (no two independent
2-torsion points). It splits further by whether `E` has a single nontrivial rational
2-torsion point at all: none at all (H1, no rational 2-isogeny) versus exactly one
(H2, a rational 2-isogeny but not full 2-torsion). These are the two genuinely different
descent cases for the 2-primary part of Sha (irreducible 2-division cubic vs. a rational
root with nonsquare quadratic discriminant), and neither covers the other.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ x : E.Point, x ≠ 0 ∧ (2 : ℕ) • x = 0) →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) →
    (∃ x : E.Point, x ≠ 0 ∧ (2 : ℕ) • x = 0) →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 E _ hno2full
  by_cases htors : ∃ x : E.Point, x ≠ 0 ∧ (2 : ℕ) • x = 0
  · exact h2 E hno2full htors
  · exact h1 E htors

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1
