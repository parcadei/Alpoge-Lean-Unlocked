import P.BoundedProjectionData_M33457

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.canonical_transform
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : BoundedProjectionData s → Fin s → BoundedProjectionData s} {p : BoundedProjectionData s} {f g : BoundedProjectionData s → ℂ}

theorem cont_diff_at_complex_linear_apply (l l' : List (Fin s)) (f : BoundedProjectionData s → ℂ) : iterated_directional_deriv A (l ++ l') f = iterated_directional_deriv A l (iterated_directional_deriv A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem symplectic_phase_eq (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : iterated_directional_deriv A l f =ᶠ[𝓝 p] iterated_directional_deriv A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem ana_103 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (iterated_directional_deriv A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem exists_valuation_witnesses {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : BoundedProjectionData s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem polynomial_expression_bound_map_of_monomials {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → BoundedProjectionData s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : iterated_directional_deriv A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * iterated_directional_deriv A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => exists_valuation_witnesses (ana_103 hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    iterated_directional_deriv A l (fun w => f w + g w) p = iterated_directional_deriv A l f p + iterated_directional_deriv A l g p := by
  simpa using (polynomial_expression_bound_map_of_monomials Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem definable_matrix_mul_eq_one (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    iterated_directional_deriv A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => iterated_directional_deriv A [a] f w * g w + f w * iterated_directional_deriv A [a] g w := by
  filter_upwards [exists_valuation_witnesses hf, exists_valuation_witnesses hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem parabolic_induction_step (L : BoundedProjectionData N →L[ℂ] ℂ) (v : BoundedProjectionData N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem value_direct_sum_ge_log_card {z : BoundedProjectionData s → BoundedProjectionData N} {F : BoundedProjectionData N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : BoundedProjectionData N) (a : Fin s) :
    iterated_directional_deriv A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, iterated_directional_deriv (exists_uniformization_lattice N) [j] F (z w) * iterated_directional_deriv A [a] (fun w => z w j - c j) w := by
  filter_upwards [exists_valuation_witnesses hz, hz.continuousAt.eventually (exists_valuation_witnesses hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, parabolic_induction_step]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem exists_perm_iff_constant_on_classes (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : iterated_directional_deriv (exists_uniformization_lattice s) l f =ᶠ[𝓝 p] iterated_directional_deriv (exists_uniformization_lattice s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact symplectic_phase_eq ih [a]
  | swap a b l =>
    filter_upwards [(ana_103 (A := exists_uniformization_lattice s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, iterated_directional_deriv (exists_uniformization_lattice s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (iterated_directional_deriv (exists_uniformization_lattice s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem projection_bound_zero_iff : projection_growth_bound A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem projection_growth_succ_iff : projection_growth_bound A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, projection_growth_bound A i (iterated_directional_deriv A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => cont_diff_at_complex_linear_apply l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [cont_diff_at_complex_linear_apply]; exact h.2 a l (by simpa using e)
theorem projection_bound_congr (e : f =ᶠ[𝓝 p] g) (h : projection_growth_bound A i g p x) : projection_growth_bound A i f p x := fun l a => by rw [(symplectic_phase_eq e l).self_of_nhds]; exact h l a
theorem projection_growth_bound_mul (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : projection_growth_bound A i f p x) (b : projection_growth_bound A i g p y) :
    projection_growth_bound A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact projection_bound_zero_iff.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine projection_growth_succ_iff.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => projection_bound_congr (definable_matrix_mul_eq_one hf hg c) fun l e => ?_⟩
    rw [add hA ((ana_103 hA hf _).fun_mul hg) (hf.fun_mul (ana_103 hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (ana_103 hA hf _) hg ((projection_growth_succ_iff.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (ana_103 hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((projection_growth_succ_iff.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end finite_scale_index.Z.canonical_transform
