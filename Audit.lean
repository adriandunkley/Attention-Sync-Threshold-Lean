/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
import Attention

/-!
# Axiom audit

Every theorem of the development, with the axioms it depends on. The build fails if any of
these changes.
-/

/-- info: 'Attention.hasDerivAt_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.hasDerivAt_f

/-- info: 'Attention.f_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f_zero

/-- info: 'Attention.f_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f_neg

/-- info: 'Attention.f'_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f'_neg

/-- info: 'Attention.probe_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.probe_self

/-- info: 'Attention.hasDerivAt_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.hasDerivAt_probe

/-- info: 'Attention.repelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.repelled

/-- info: 'Attention.form_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.form_single

/-- info: 'Attention.rho_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.rho_neg

/-- info: 'Attention.sum_cot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_cot

/-- info: 'Attention.sum_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_sin

/-- info: 'Attention.rho_sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.rho_sum_neg

/-- info: 'Attention.f_sub_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f_sub_two_pi

/-- info: 'Attention.f'_sub_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f'_sub_two_pi

/-- info: 'Attention.f'_two_pi_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f'_two_pi_sub

/-- info: 'Attention.f_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f_pos

/-- info: 'Attention.f_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f_nonpos

/-- info: 'Attention.gap_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.gap_lt_pi

/-- info: 'Attention.f'_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f'_eq

/-- info: 'Attention.rho_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.rho_half

/-- info: 'Attention.rhoAngle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.rhoAngle_eq

/-- info: 'Attention.tan_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.tan_identity

/-- info: 'Attention.rhoAngle_sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.rhoAngle_sum_neg

/-- info: 'Attention.three_cluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.three_cluster

/-- info: 'Attention.two_cluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.two_cluster

/-- info: 'Attention.tri_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.tri_zero

/-- info: 'Attention.tri_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.tri_one

/-- info: 'Attention.tri_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.tri_two

/-- info: 'Attention.cos_two_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.cos_two_pi_div_three

/-- info: 'Attention.sin_sq_two_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sin_sq_two_pi_div_three

/-- info: 'Attention.f'_two_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f'_two_pi_div_three

/-- info: 'Attention.f_four_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f_four_pi_div_three

/-- info: 'Attention.f'_four_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.f'_four_pi_div_three

/-- info: 'Attention.fin_three' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Attention.fin_three

/-- info: 'Attention.triangle_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.triangle_stationary

/-- info: 'Attention.triangle_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.triangle_form

/-- info: 'Attention.triangle_stable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.triangle_stable_iff

/-- info: 'Attention.g_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.g_neg

/-- info: 'Attention.form_sin_add_form_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.form_sin_add_form_cos

/-- info: 'Attention.sum_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_perm

/-- info: 'Attention.sum_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_pair

/-- info: 'Attention.sum_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_force

/-- info: 'Attention.sum_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_term

/-- info: 'Attention.sum_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_kernel

/-- info: 'Attention.sum_spread3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_spread3

/-- info: 'Attention.harmonic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.harmonic_bound

/-- info: 'Attention.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.mass_pos

/-- info: 'Attention.spread_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.spread_pos

/-- info: 'Attention.harmonic_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.harmonic_neg

/-- info: 'Attention.unstable_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.unstable_of_certificate

/-- info: 'Attention.sum_neg_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.sum_neg_of

/-- info: 'Attention.harmonic_neg_of_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.harmonic_neg_of_strict

/-- info: 'Attention.unstable_of_strict_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.unstable_of_strict_certificate

/-- info: 'Attention.kernel_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.kernel_translate

/-- info: 'Attention.kernel_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.kernel_swap

/-- info: 'Attention.kernel_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.kernel_rotate

/-- info: 'Attention.kernel_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.kernel_gap

/-- info: 'Attention.spread3_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Attention.spread3_gap
