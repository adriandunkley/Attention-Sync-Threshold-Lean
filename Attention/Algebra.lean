/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Mathlib.Tactic

/-!
# The half-angle inequality

Three positive numbers with `a + b + c = a b c` are the tangents of the half-gaps of three points
on a circle whose gaps are all smaller than a half-turn. For such numbers and `β > -2/3`,

`ρ_β (a) + ρ_β (b) + ρ_β (c) < 0`,  `ρ_β (t) = (1 - t²)/(2t) - β · 2t/(1 + t²)`.

In terms of the gap `θ = 2 arctan t`, `ρ_β (t) = cot θ - β sin θ`. Equality at `β = -2/3` holds
only for `a = b = c = √3`, the equilateral triangle.
-/

@[expose] public section

noncomputable section

namespace Attention

/-- `cot θ - β sin θ` as a function of `t = tan (θ/2)`. -/
def rho (β t : ℝ) : ℝ := (1 - t ^ 2) / (2 * t) - β * (2 * t / (1 + t ^ 2))

theorem rho_neg (β t : ℝ) : rho β (-t) = -rho β t := by
  rw [rho, rho]
  have h1 : (1 - (-t) ^ 2) / (2 * -t) = -((1 - t ^ 2) / (2 * t)) := by
    rw [neg_sq, mul_neg, div_neg]
  have h2 : 2 * -t / (1 + (-t) ^ 2) = -(2 * t / (1 + t ^ 2)) := by
    rw [neg_sq, mul_neg, neg_div]
  rw [h1, h2]
  ring

/-- The sum of the cotangents of the gaps. -/
theorem sum_cot {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = a * b * c) :
    (1 - a ^ 2) / (2 * a) + (1 - b ^ 2) / (2 * b) + (1 - c ^ 2) / (2 * c)
      = ((a * b + b * c + c * a) - (a * b * c) ^ 2) / (2 * (a * b * c)) := by
  have e : (1 - a ^ 2) / (2 * a) + (1 - b ^ 2) / (2 * b) + (1 - c ^ 2) / (2 * c)
      = ((a * b + b * c + c * a) - (a * b * c) * (a + b + c)) / (2 * (a * b * c)) := by
    field_simp
    ring
  rw [e, h]
  ring

/-- The sum of the sines of the gaps. -/
theorem sum_sin {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = a * b * c)
    (he : a * b + b * c + c * a ≠ 1) :
    2 * a / (1 + a ^ 2) + 2 * b / (1 + b ^ 2) + 2 * c / (1 + c ^ 2)
      = 4 * (a * b * c) / ((a * b + b * c + c * a) - 1) := by
  have h1 : (1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2) = ((a * b + b * c + c * a) - 1) ^ 2 := by
    linear_combination (a + b + c - a * b * c) * h
  have h2 : a * (1 + b ^ 2) * (1 + c ^ 2) + b * (1 + a ^ 2) * (1 + c ^ 2)
      + c * (1 + a ^ 2) * (1 + b ^ 2) = 2 * (a * b * c) * ((a * b + b * c + c * a) - 1) := by
    linear_combination (1 + (a * b + b * c + c * a)) * h
  have he' : (a * b + b * c + c * a) - 1 ≠ 0 := sub_ne_zero.mpr he
  have e : 2 * a / (1 + a ^ 2) + 2 * b / (1 + b ^ 2) + 2 * c / (1 + c ^ 2)
      = 2 * (a * (1 + b ^ 2) * (1 + c ^ 2) + b * (1 + a ^ 2) * (1 + c ^ 2)
        + c * (1 + a ^ 2) * (1 + b ^ 2)) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
    field_simp
  rw [e, h1, h2]
  field_simp
  ring

/-- **The half-angle inequality.** -/
theorem rho_sum_neg {a b c β : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = a * b * c) (hβ : -2 / 3 < β) : rho β a + rho β b + rho β c < 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P = a * b * c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = a * b + b * c + c * a := ⟨_, rfl⟩
  have hPpos : 0 < P := by
    rw [hP]
    positivity
  have hepos : 0 < e := by
    rw [he]
    positivity
  -- `P² ≥ 3e` and `e² ≥ 3P²`, hence `e ≥ 9`
  have h1 : 3 * e ≤ P ^ 2 := by
    have hs : P = a + b + c := by rw [hP, h]
    rw [hs, he]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : 3 * P ^ 2 ≤ e ^ 2 := by
    have hs : P ^ 2 = (a * b * c) * (a + b + c) := by rw [hP, h]; ring
    rw [hs, he]
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have h9 : 9 ≤ e := by nlinarith
  have he1 : a * b + b * c + c * a ≠ 1 := by
    rw [← he]
    linarith
  have hA := sum_cot ha hb hc h
  have hB := sum_sin ha hb hc h he1
  rw [← hP, ← he] at hA hB
  have hsum : rho β a + rho β b + rho β c
      = (e - P ^ 2) / (2 * P) - β * (4 * P / (e - 1)) := by
    rw [← hA, ← hB, rho, rho, rho]
    ring
  rw [hsum]
  have hBpos : 0 < 4 * P / (e - 1) := div_pos (by positivity) (by linarith)
  have hAneg : (e - P ^ 2) / (2 * P) < 0 := div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  rcases le_or_gt 0 β with hβ0 | hβ0
  · have h3 : 0 ≤ β * (4 * P / (e - 1)) := mul_nonneg hβ0 hBpos.le
    linarith
  · -- `(2/3) · 4P/(e-1) ≤ (P² - e)/(2P)`
    have hkey : 2 / 3 * (4 * P / (e - 1)) ≤ (P ^ 2 - e) / (2 * P) := by
      have e1 : 2 / 3 * (4 * P / (e - 1)) = 8 * P / (3 * (e - 1)) := by
        field_simp
        ring
      rw [e1, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e - 9) (sq_nonneg P)]
    have h4 : -β * (4 * P / (e - 1)) < 2 / 3 * (4 * P / (e - 1)) :=
      mul_lt_mul_of_pos_right (by linarith) hBpos
    have h5 : (e - P ^ 2) / (2 * P) = -((P ^ 2 - e) / (2 * P)) := by
      rw [← neg_div]
      ring_nf
    rw [h5]
    linarith

end Attention
