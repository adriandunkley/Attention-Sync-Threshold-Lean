/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Attention.Basic
public import Attention.Algebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two and three clusters

* `two_cluster`: a stationary configuration of two clusters is antipodal, and both clusters
  have negative stiffness, for every `β`.
* `three_cluster`: for `β > -2/3`, every stationary configuration of three clusters at distinct
  points, with any positive masses, has a cluster of negative stiffness.
* `triangle_stable_iff`: the equilateral triangle with equal masses is stationary for every `β`
  and its linearized form is nonnegative exactly when `β ≤ -2/3`.

So `-2/3` is the exact threshold below which a three-cluster state can be stable.
-/

@[expose] public section

noncomputable section

namespace Attention

open Real Finset

theorem f_sub_two_pi (β θ : ℝ) : f β (θ - 2 * π) = f β θ := by simp [f]

theorem f'_sub_two_pi (β θ : ℝ) : f' β (θ - 2 * π) = f' β θ := by simp [f']

theorem f'_two_pi_sub (β θ : ℝ) : f' β (2 * π - θ) = f' β θ := by simp [f']

theorem f_pos {β θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < f β θ :=
  mul_pos (sin_pos_of_pos_of_lt_pi h0 hπ) (exp_pos _)

theorem f_nonpos {β θ : ℝ} (hπ : π ≤ θ) (h2 : θ ≤ 2 * π) : f β θ ≤ 0 := by
  have h : sin θ ≤ 0 := by
    have h1 : sin (θ - 2 * π) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rwa [sin_sub_two_pi] at h1
  exact mul_nonpos_iff.mpr (Or.inr ⟨h, (exp_pos _).le⟩)

/-- If two gaps balance each other with positive masses, the first is shorter than a
half-turn. -/
theorem gap_lt_pi {β a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b)
    (hab : a + b < 2 * π) (h : p * f β a = q * f β b) : a < π := by
  by_contra hcon
  have hcon' : π ≤ a := not_lt.mp hcon
  have h1 : f β a ≤ 0 := f_nonpos hcon' (by linarith)
  have h2 : q * f β b ≤ 0 := by
    rw [← h]
    exact mul_nonpos_iff.mpr (Or.inl ⟨hp.le, h1⟩)
  have h4 : 0 < q * f β b := mul_pos hq (f_pos hb (by linarith))
  linarith

/-- `f_β' / f_β = cot θ - β sin θ`. -/
def rhoAngle (β θ : ℝ) : ℝ := cos θ / sin θ - β * sin θ

theorem f'_eq (β : ℝ) {θ : ℝ} (h : sin θ ≠ 0) : f' β θ = rhoAngle β θ * f β θ := by
  have e : cos θ / sin θ * sin θ = cos θ := by field_simp
  have e2 : rhoAngle β θ * f β θ
      = (cos θ / sin θ * sin θ - β * sin θ ^ 2) * exp (β * cos θ) := by
    unfold rhoAngle f
    ring
  rw [e2, e, f']
  ring

theorem rho_half {β s c : ℝ} (hs : 0 < s) (hc : 0 < c) (h : s ^ 2 + c ^ 2 = 1) :
    rho β (s / c) = (2 * c ^ 2 - 1) / (2 * s * c) - β * (2 * s * c) := by
  have e1 : (1 - (s / c) ^ 2) / (2 * (s / c)) = (2 * c ^ 2 - 1) / (2 * s * c) := by
    have h1 : 1 - (s / c) ^ 2 = (2 * c ^ 2 - 1) / c ^ 2 := by
      field_simp
      linarith
    rw [h1]
    field_simp
  have e2 : 2 * (s / c) / (1 + (s / c) ^ 2) = 2 * s * c := by
    have h1 : 1 + (s / c) ^ 2 = 1 / c ^ 2 := by
      field_simp
      linarith
    rw [h1]
    field_simp
  rw [rho, e1, e2]

/-- The half-angle substitution `t = tan (θ/2)`. -/
theorem rhoAngle_eq {β θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    rhoAngle β θ = rho β (sin (θ / 2) / cos (θ / 2)) := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring
  have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]
    congr 1
    ring
  rw [rhoAngle, h1, h2, rho_half hs hc (sin_sq_add_cos_sq _)]

/-- The tangents of three angles with sum `π` have equal sum and product. -/
theorem tan_identity {sA cA sB cB sC cC tA tB tC : ℝ} (hA : sA = tA * cA) (hB : sB = tB * cB)
    (hC : sC = tC * cC) (hs : sC = sA * cB + cA * sB) (hc : cC = -(cA * cB - sA * sB))
    (h0 : cA * cB * cC ≠ 0) : tA + tB + tC = tA * tB * tC := by
  have z : sA * cB * cC + cA * sB * cC + cA * cB * sC - sA * sB * sC = 0 := by
    linear_combination (-cC) * hs + sC * hc
  have e : cA * cB * cC * (tA + tB + tC - tA * tB * tC) = 0 := by
    rw [hA, hB, hC] at z
    linear_combination z
  rcases mul_eq_zero.mp e with h | h
  · exact absurd h h0
  · linarith

/-- **The sum of `cot θ - β sin θ` over three gaps is negative for `β > -2/3`.** -/
theorem rhoAngle_sum_neg {β a b c : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π)
    (hc : 0 < c) (hc' : c < π) (h : a + b + c = 2 * π) (hβ : -2 / 3 < β) :
    rhoAngle β a + rhoAngle β b + rhoAngle β c < 0 := by
  have hsa : 0 < sin (a / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hca : 0 < cos (a / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsb : 0 < sin (b / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcb : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : 0 < sin (c / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcc : 0 < cos (c / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hC : c / 2 = π - (a / 2 + b / 2) := by linarith
  have hs : sin (c / 2) = sin (a / 2) * cos (b / 2) + cos (a / 2) * sin (b / 2) := by
    rw [hC, sin_pi_sub, sin_add]
  have hc2 : cos (c / 2) = -(cos (a / 2) * cos (b / 2) - sin (a / 2) * sin (b / 2)) := by
    rw [hC, cos_pi_sub, cos_add]
  have hid := tan_identity (div_mul_cancel₀ (sin (a / 2)) hca.ne').symm
    (div_mul_cancel₀ (sin (b / 2)) hcb.ne').symm (div_mul_cancel₀ (sin (c / 2)) hcc.ne').symm
    hs hc2 (by positivity)
  rw [rhoAngle_eq ha ha', rhoAngle_eq hb hb', rhoAngle_eq hc hc']
  exact rho_sum_neg (div_pos hsa hca) (div_pos hsb hcb) (div_pos hsc hcc) hid hβ

/-- **Three clusters.** For `β > -2/3`, a stationary configuration of three clusters at distinct
points of the circle, with any positive masses, has a cluster of negative stiffness. -/
theorem three_cluster {β : ℝ} {w x : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (h01 : x 0 < x 1)
    (h12 : x 1 < x 2) (h20 : x 2 < x 0 + 2 * π) (hs : IsStationary β w x) (hβ : -2 / 3 < β) :
    ∃ i, stiffness β w x i < 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x 2 - x 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x 0 + 2 * π - x 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have habc : a + b + c = 2 * π := by rw [ha, hb, hc]; ring
  have d01 : x 0 - x 1 = -a := by rw [ha]; ring
  have d02 : x 0 - x 2 = c - 2 * π := by rw [hc]; ring
  have d10 : x 1 - x 0 = a := by rw [ha]
  have d12 : x 1 - x 2 = -b := by rw [hb]; ring
  have d20 : x 2 - x 0 = -(c - 2 * π) := by rw [hc]; ring
  have d21 : x 2 - x 1 = b := by rw [hb]
  -- the three balance equations
  have e0 : w 2 * f β c = w 1 * f β a := by
    have E := hs 0
    rw [force, Fin.sum_univ_three, sub_self, f_zero, d01, d02, f_neg, f_sub_two_pi] at E
    linarith
  have e1 : w 0 * f β a = w 2 * f β b := by
    have E := hs 1
    rw [force, Fin.sum_univ_three, sub_self, f_zero, d10, d12, f_neg] at E
    linarith
  have e2 : w 1 * f β b = w 0 * f β c := by
    have E := hs 2
    rw [force, Fin.sum_univ_three, sub_self, f_zero, d20, d21, f_neg, f_sub_two_pi] at E
    linarith
  -- every gap is shorter than a half-turn
  have ha1 : a < π := gap_lt_pi (hw 0) (hw 2) hb0 (by linarith) e1
  have hb1 : b < π := gap_lt_pi (hw 1) (hw 0) hc0 (by linarith) e2
  have hc1 : c < π := gap_lt_pi (hw 2) (hw 1) ha0 (by linarith) e0
  have hfa : 0 < f β a := f_pos ha0 ha1
  have hfb : 0 < f β b := f_pos hb0 hb1
  have hsum := rhoAngle_sum_neg ha0 ha1 hb0 hb1 hc0 hc1 habc hβ
  have ra := f'_eq β (sin_pos_of_pos_of_lt_pi ha0 ha1).ne'
  have rb := f'_eq β (sin_pos_of_pos_of_lt_pi hb0 hb1).ne'
  have rc := f'_eq β (sin_pos_of_pos_of_lt_pi hc0 hc1).ne'
  -- the three stiffnesses
  have st0 : stiffness β w x 0 = w 1 * f' β a + w 2 * f' β c := by
    simp [stiffness, Fin.sum_univ_three, d01, d02, f'_neg, f'_sub_two_pi]
  have st1 : stiffness β w x 1 = w 0 * f' β a + w 2 * f' β b := by
    simp [stiffness, Fin.sum_univ_three, d10, d12, f'_neg]
  have st2 : stiffness β w x 2 = w 0 * f' β c + w 1 * f' β b := by
    have d20' : x 2 - x 0 = 2 * π - c := by rw [hc]; ring
    simp [stiffness, Fin.sum_univ_three, d20', d21, f'_two_pi_sub]
  by_contra hcon
  have hall : ∀ i, 0 ≤ stiffness β w x i := fun i => not_lt.mp fun h => hcon ⟨i, h⟩
  have T0 : 0 ≤ w 1 * f β a * (rhoAngle β a + rhoAngle β c) := by
    have h := hall 0
    rw [st0, ra, rc] at h
    linear_combination h + rhoAngle β c * e0
  have T1 : 0 ≤ w 0 * f β a * (rhoAngle β a + rhoAngle β b) := by
    have h := hall 1
    rw [st1, ra, rb] at h
    linear_combination h - rhoAngle β b * e1
  have T2 : 0 ≤ w 1 * f β b * (rhoAngle β c + rhoAngle β b) := by
    have h := hall 2
    rw [st2, rc, rb] at h
    linear_combination h - rhoAngle β c * e2
  have U0 := (mul_nonneg_iff_of_pos_left (mul_pos (hw 1) hfa)).mp T0
  have U1 := (mul_nonneg_iff_of_pos_left (mul_pos (hw 0) hfa)).mp T1
  have U2 := (mul_nonneg_iff_of_pos_left (mul_pos (hw 1) hfb)).mp T2
  linarith

/-- **Two clusters.** A stationary configuration of two clusters at distinct points is
antipodal, and both clusters have negative stiffness, whatever `β` is. -/
theorem two_cluster {β : ℝ} {w x : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (h01 : x 0 < x 1)
    (h10 : x 1 < x 0 + 2 * π) (hs : IsStationary β w x) :
    x 1 = x 0 + π ∧ ∀ i, stiffness β w x i < 0 := by
  have hf : f β (x 1 - x 0) = 0 := by
    have E := hs 1
    rw [force, Fin.sum_univ_two, sub_self, f_zero, mul_zero, add_zero] at E
    rcases mul_eq_zero.mp E with h | h
    · exact absurd h (hw 0).ne'
    · exact h
  have hsin : sin (x 1 - x 0) = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact h
    · exact absurd h (exp_pos _).ne'
  have hd : x 1 - x 0 = π := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsin (sin_pos_of_pos_of_lt_pi (by linarith) hlt).ne'
    · have h1 : sin (x 1 - x 0 - 2 * π) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      rw [sin_sub_two_pi] at h1
      exact absurd hsin h1.ne
  have hf' : f' β π = -exp (-β) := by
    rw [f', cos_pi, sin_pi]
    ring_nf
  have d01 : x 0 - x 1 = -π := by linarith
  have s0 : stiffness β w x 0 = w 1 * f' β π := by
    simp [stiffness, Fin.sum_univ_two, d01, f'_neg]
  have s1 : stiffness β w x 1 = w 0 * f' β π := by
    simp [stiffness, Fin.sum_univ_two, hd]
  refine ⟨by linarith, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [s0, hf']
    nlinarith [mul_pos (hw 1) (exp_pos (-β))]
  · rw [s1, hf']
    nlinarith [mul_pos (hw 0) (exp_pos (-β))]

/-! ### The equilateral triangle -/

/-- Three equally spaced points. -/
def tri (i : Fin 3) : ℝ := 2 * π / 3 * (i : ℝ)

theorem tri_zero : tri 0 = 0 := by simp [tri]

theorem tri_one : tri 1 = 2 * π / 3 := by simp [tri]

theorem tri_two : tri 2 = 4 * π / 3 := by
  simp only [tri, Fin.val_two, Nat.cast_ofNat]
  ring

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  have e : 2 * π / 3 = π - π / 3 := by ring
  rw [e, cos_pi_sub, cos_pi_div_three]
  norm_num

theorem sin_sq_two_pi_div_three : sin (2 * π / 3) ^ 2 = 3 / 4 := by
  have h := sin_sq_add_cos_sq (2 * π / 3)
  rw [cos_two_pi_div_three] at h
  linarith

theorem f'_two_pi_div_three (β : ℝ) :
    f' β (2 * π / 3) = -exp (-β / 2) * (1 / 2 + 3 * β / 4) := by
  have e : β * (-1 / 2) = -β / 2 := by ring
  rw [f', cos_two_pi_div_three, sin_sq_two_pi_div_three, e]
  ring

theorem f_four_pi_div_three (β : ℝ) : f β (4 * π / 3) = -f β (2 * π / 3) := by
  have e : 4 * π / 3 = -(2 * π / 3 - 2 * π) := by ring
  rw [e, f_neg, f_sub_two_pi]

theorem f'_four_pi_div_three (β : ℝ) : f' β (4 * π / 3) = f' β (2 * π / 3) := by
  have e : 4 * π / 3 = -(2 * π / 3 - 2 * π) := by ring
  rw [e, f'_neg, f'_sub_two_pi]

theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

/-- The equilateral triangle with equal masses is stationary for every `β`. -/
theorem triangle_stationary (β m : ℝ) : IsStationary β (fun _ => m) tri := by
  have d1 : 2 * π / 3 - 4 * π / 3 = -(2 * π / 3) := by ring
  have d2 : 4 * π / 3 - 2 * π / 3 = 2 * π / 3 := by ring
  intro i
  rcases fin_three i with rfl | rfl | rfl
  · rw [force, Fin.sum_univ_three, tri_zero, tri_one, tri_two, sub_self, zero_sub, zero_sub,
      f_zero, f_neg, f_neg, f_four_pi_div_three]
    ring
  · rw [force, Fin.sum_univ_three, tri_zero, tri_one, tri_two, sub_self, sub_zero, d1,
      f_zero, f_neg]
    ring
  · rw [force, Fin.sum_univ_three, tri_zero, tri_one, tri_two, sub_self, sub_zero, d2,
      f_zero, f_four_pi_div_three]
    ring

/-- The linearized form at the equilateral triangle. -/
theorem triangle_form (β m : ℝ) (v : Fin 3 → ℝ) :
    form β (fun _ => m) tri v
      = -(2 * m ^ 2 * exp (-β / 2)) * (1 / 2 + 3 * β / 4)
        * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) := by
  have d1 : 2 * π / 3 - 4 * π / 3 = -(2 * π / 3) := by ring
  have d2 : 4 * π / 3 - 2 * π / 3 = 2 * π / 3 := by ring
  simp only [form, Fin.sum_univ_three, tri_zero, tri_one, tri_two, sub_self, zero_sub, sub_zero,
    d1, d2, f'_neg, f'_four_pi_div_three, f'_two_pi_div_three]
  ring

/-- **The triangle is linearly stable exactly for `β ≤ -2/3`.** -/
theorem triangle_stable_iff {β m : ℝ} (hm : m ≠ 0) :
    (∀ v, 0 ≤ form β (fun _ => m) tri v) ↔ β ≤ -2 / 3 := by
  have hpos : 0 < 2 * m ^ 2 * exp (-β / 2) := by positivity
  constructor
  · intro h
    have h1 := h (fun i => if i = 0 then 1 else 0)
    rw [triangle_form] at h1
    simp only [↓reduceIte, Fin.reduceEq] at h1
    nlinarith
  · intro h v
    rw [triangle_form]
    have hq : 0 ≤ (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 := by positivity
    have h2 : 0 ≤ -(2 * m ^ 2 * exp (-β / 2)) * (1 / 2 + 3 * β / 4) := by nlinarith
    exact mul_nonneg h2 hq

end Attention
