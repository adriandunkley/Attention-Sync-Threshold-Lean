/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Algebra.BigOperators.Field

/-!
# Self-attention dynamics on the circle

`n` clusters of tokens sit at angles `x_i` on the circle and carry masses `w_i > 0`. They move by

`x_i' = - ∑_j w_j f_β (x_i - x_j)`,  `f_β (θ) = sin θ · exp (β cos θ)`.

For `β = 0` this is the Kuramoto model with identical oscillators; for general `β` it is the
unnormalized self-attention dynamics of Geshkovski, Letrouit, Polyanskiy and Rigollet restricted
to the circle.

This file fixes the vocabulary.

* `force β w x i` is the sum above, so the velocity of cluster `i` is `-force β w x i`.
* `IsStationary β w x` says every force vanishes.
* `stiffness β w x i` is the derivative of the force on cluster `i` with respect to its own
  position, the other clusters being held fixed (`hasDerivAt_probe`).
* `form β w x v` is the quadratic form `∑_{i,j} w_i w_j f_β' (x_i - x_j) (v_i - v_j)²`. Along the
  linearized flow, `d/dt ∑ w_i v_i² = - form β w x v`, so the configuration is linearly stable in
  the weighted norm exactly when the form is nonnegative.

A cluster with negative stiffness is repelled from its own position (`repelled`), and the form
is negative on the perturbation that moves that cluster alone (`form_single`).
-/

@[expose] public section

noncomputable section

namespace Attention

open Real Finset

/-- The interaction function `f_β (θ) = sin θ · exp (β cos θ)`. -/
def f (β θ : ℝ) : ℝ := sin θ * exp (β * cos θ)

/-- The derivative of `f_β`. -/
def f' (β θ : ℝ) : ℝ := exp (β * cos θ) * (cos θ - β * sin θ ^ 2)

theorem hasDerivAt_f (β θ : ℝ) : HasDerivAt (f β) (f' β θ) θ := by
  have h1 : HasDerivAt (fun t => β * cos t) (β * -sin θ) θ := (hasDerivAt_cos θ).const_mul β
  have h2 : HasDerivAt (fun t => exp (β * cos t)) (exp (β * cos θ) * (β * -sin θ)) θ := h1.exp
  have h3 : HasDerivAt (fun t => sin t * exp (β * cos t))
      (cos θ * exp (β * cos θ) + sin θ * (exp (β * cos θ) * (β * -sin θ))) θ :=
    (hasDerivAt_sin θ).mul h2
  have e : f' β θ = cos θ * exp (β * cos θ) + sin θ * (exp (β * cos θ) * (β * -sin θ)) := by
    unfold f'
    ring
  rw [e]
  exact h3

theorem f_zero (β : ℝ) : f β 0 = 0 := by simp [f]

theorem f_neg (β θ : ℝ) : f β (-θ) = -f β θ := by simp [f]

theorem f'_neg (β θ : ℝ) : f' β (-θ) = f' β θ := by simp [f']

variable {n : ℕ}

/-- The force on cluster `i`; its velocity is `-force β w x i`. -/
def force (β : ℝ) (w x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, w j * f β (x i - x j)

/-- Every cluster is at rest. -/
def IsStationary (β : ℝ) (w x : Fin n → ℝ) : Prop := ∀ i, force β w x i = 0

/-- The force that the other clusters would exert on cluster `i` if it sat at `y`. -/
def probe (β : ℝ) (w x : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  ∑ j, if j = i then 0 else w j * f β (y - x j)

/-- The derivative of the force on cluster `i` with respect to its own position. -/
def stiffness (β : ℝ) (w x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j = i then 0 else w j * f' β (x i - x j)

/-- The quadratic form of the linearization, summed over ordered pairs. -/
def form (β : ℝ) (w x v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * f' β (x i - x j) * (v i - v j) ^ 2

theorem probe_self (β : ℝ) (w x : Fin n → ℝ) (i : Fin n) : probe β w x i (x i) = force β w x i := by
  rw [probe, force]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, sub_self, f_zero, mul_zero]
  · rfl

theorem hasDerivAt_probe (β : ℝ) (w x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    HasDerivAt (probe β w x i) (∑ j, if j = i then 0 else w j * f' β (y - x j)) y := by
  have h : ∀ j ∈ (univ : Finset (Fin n)),
      HasDerivAt (fun t => if j = i then 0 else w j * f β (t - x j))
        (if j = i then 0 else w j * f' β (y - x j)) y := by
    intro j _
    split_ifs
    · exact hasDerivAt_const y 0
    · have h1 : HasDerivAt (fun t => t - x j) 1 y := (hasDerivAt_id y).sub_const (x j)
      have h2 := (hasDerivAt_f β (y - x j)).comp y h1
      rw [mul_one] at h2
      exact h2.const_mul (w j)
  have h3 := HasDerivAt.fun_sum h
  convert h3 using 1
  ext t
  rw [probe]

/-- **A cluster with negative stiffness is repelled.** If the configuration is stationary and
cluster `i` has negative stiffness, then displacing it slightly, with the others held fixed,
gives it a velocity `-probe` that points further away. -/
theorem repelled {β : ℝ} {w x : Fin n → ℝ} {i : Fin n} (hs : IsStationary β w x)
    (hneg : stiffness β w x i < 0) :
    ∀ᶠ y in nhdsWithin (x i) {x i}ᶜ, (y - x i) * probe β w x i y < 0 := by
  have hd : HasDerivAt (probe β w x i) (stiffness β w x i) (x i) := hasDerivAt_probe β w x i (x i)
  have h0 : probe β w x i (x i) = 0 := by rw [probe_self, hs i]
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev := ht.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, self_mem_nhdsWithin] with y hy hne
  have hyne : y - x i ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field, h0, sub_zero] at hy
  have hsq : 0 < (y - x i) ^ 2 := by positivity
  have h1 : probe β w x i y / (y - x i) * (y - x i) ^ 2 < 0 := mul_neg_of_neg_of_pos hy hsq
  have h2 : probe β w x i y / (y - x i) * (y - x i) ^ 2 = (y - x i) * probe β w x i y := by
    field_simp
  rw [h2] at h1
  exact h1

/-- The form on the perturbation that moves cluster `i` alone is `2 w_i` times its stiffness. -/
theorem form_single (β : ℝ) (w x : Fin n → ℝ) (i : Fin n) :
    form β w x (fun k => if k = i then 1 else 0) = 2 * w i * stiffness β w x i := by
  classical
  rw [form, stiffness]
  have h1 : ∀ k, ∑ j, w k * w j * f' β (x k - x j)
      * ((if k = i then (1 : ℝ) else 0) - (if j = i then (1 : ℝ) else 0)) ^ 2
      = if k = i then w i * ∑ j, (if j = i then 0 else w j * f' β (x i - x j))
        else w k * w i * f' β (x k - x i) := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [↓reduceIte, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = k
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        ring
    · simp only [hk, ↓reduceIte]
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (mem_univ i) h
  rw [sum_congr rfl fun k _ => h1 k, sum_ite, filter_eq' univ i]
  simp only [mem_univ, ↓reduceIte, sum_singleton]
  have h2 : ∑ k ∈ univ.filter (fun k => ¬k = i), w k * w i * f' β (x k - x i)
      = w i * ∑ j, (if j = i then 0 else w j * f' β (x i - x j)) := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    · simp only [hj, not_false_eq_true, ↓reduceIte]
      have e : x j - x i = -(x i - x j) := by ring
      rw [e, f'_neg]
      ring
  rw [h2]
  ring

end Attention
