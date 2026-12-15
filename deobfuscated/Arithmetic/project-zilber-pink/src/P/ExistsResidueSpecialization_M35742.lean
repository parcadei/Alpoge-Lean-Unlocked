import P.WittCoordinateLift_M18870
import P.OneMatrixAction_M26240

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem is_integral_map_of_integral_image {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem is_integral_div_pow_of_chart (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem is_integral_of_subalgebra_inclusion (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := is_integral_map_of_integral_image (.id F) (fun _ m => is_integral_div_pow_of_chart (l m)) i
def localize_at_element (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem le_extension_of_mem (m : h ∈ S) : S ≤ localize_at_element S h m := fun a u => ⟨0, by simpa using u⟩
theorem inv_mem_localization (m : h ∈ S) : h⁻¹ ∈ localize_at_element S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem localize_at_element_le (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : localize_at_element S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem localization_compatibility (m : h ∈ S) (n : h ≠ 0) (e : S' = localize_at_element S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, inv_mem_localization m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem etale_inclusion_of_localization (m : h ∈ S) (n : h ≠ 0) (e : S' = localize_at_element S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := localization_compatibility m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem exists_hom_extension_of_unit (m : h ∈ S) (n : h ≠ 0) (e : S' = localize_at_element S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := localization_compatibility m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem integral_pow_mul_of_localization (m : h ∈ S) (i : IsIntegral (localize_at_element S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (le_extension_of_mem m)).toAlgebra
  haveI := localization_compatibility m n rfl (le_extension_of_mem m)
  haveI : IsScalarTower S (localize_at_element S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem hom_ext_sup {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem ring_hom_ext_of_closure {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra Alg_100 F] {O O' : Subring ℂ}
theorem mem_top_specializations_iff : a ∈ algebraic_relation_of_cofinite_specializations F O ↔ ∃ c : Alg_100, c.1 ∈ O ∧ algebraMap Alg_100 F c = a := Iff.rfl
theorem derivation_variable_mem_supported {c : Alg_100} (m : c.1 ∈ O) : algebraMap Alg_100 F c ∈ algebraic_relation_of_cofinite_specializations F O := ⟨c, m, rfl⟩
theorem specialization_mono_1 (l : O ≤ O') : algebraic_relation_of_cofinite_specializations F O ≤ algebraic_relation_of_cofinite_specializations F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem weighted_sum_bound_1 (l : ∀ c : Alg_100, c.1 ∈ O → algebraMap Alg_100 F c ∈ S) : algebraic_relation_of_cofinite_specializations F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def sq_le_sum_norm_pow_sq (σ : ℂ ≃+* ℂ) (c : Alg_100) : Alg_100 := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem exists_ne_zero_and_nat_for_all_valuations : ThresholdIndexedPath 3 := ⟨three_pos, dvd_rfl⟩

namespace LocalEvaluationField
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : transform_compatible D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : matrix_transformation_group D.n}
instance : CharZero W.F := (algebraMap Alg_100 W.F).charZero_iff (algebraMap Alg_100 W.F).injective |>.1 inferInstance
theorem IntegralMatrixHypotheses.pow_mul_mem_of_span_mul_le (h : W.IntegralMatrixHypotheses y a z) : a ∈ W.L y := h.2.1
theorem eval_eq_residue_of_close (m : y ∈ D.X) (a : W.L y) : W.IntegralMatrixHypotheses y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem IntegralMatrixHypotheses.lift_unique_of_jacobian (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem IntegralMatrixHypotheses.add (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y b z') : W.IntegralMatrixHypotheses y (a + b) (z + z') :=
  ⟨h.1, add_mem h.pow_mul_mem_of_span_mul_le h'.pow_mul_mem_of_span_mul_le, (map_add _ (⟨a, h.pow_mul_mem_of_span_mul_le⟩ : W.L y) ⟨b, h'.pow_mul_mem_of_span_mul_le⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem IntegralMatrixHypotheses.mul (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y b z') : W.IntegralMatrixHypotheses y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.pow_mul_mem_of_span_mul_le h'.pow_mul_mem_of_span_mul_le, (map_mul _ (⟨a, h.pow_mul_mem_of_span_mul_le⟩ : W.L y) ⟨b, h'.pow_mul_mem_of_span_mul_le⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem IntegralMatrixHypotheses.exi_106 (h : W.IntegralMatrixHypotheses y a z) : W.IntegralMatrixHypotheses y (-a) (-z) := ⟨h.1, neg_mem h.pow_mul_mem_of_span_mul_le, (map_neg _ (⟨a, h.pow_mul_mem_of_span_mul_le⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem IntegralMatrixHypotheses.fg_adjoin_and_is_transcendence_basis (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y b z') : W.IntegralMatrixHypotheses y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.exi_106
theorem valuation_degree_bound_aux (m : y ∈ D.X) : W.IntegralMatrixHypotheses y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem finite_place_approximation (m : y ∈ D.X) : W.IntegralMatrixHypotheses y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem integral_matrix_diagonal (m : y ∈ D.X) (n : ℕ) : W.IntegralMatrixHypotheses y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem IntegralMatrixHypotheses.pow (h : W.IntegralMatrixHypotheses y a z) (n : ℕ) : W.IntegralMatrixHypotheses y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using valuation_degree_bound_aux h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem polynomial_eval_congr_mod_maximal {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.IntegralMatrixHypotheses y (a i) (z i)) :
    W.IntegralMatrixHypotheses y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using finite_place_approximation m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem IntegralMatrixHypotheses.eval_ne_zero_iff_eventually (h : W.IntegralMatrixHypotheses y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (eval_eq_residue_of_close h.1 ⟨_, i⟩)).lift_unique_of_jacobian (mul_inv_cancel₀ n ▸ valuation_degree_bound_aux h.1)
  simp [e] at this
theorem IntegralMatrixHypotheses.int (h : W.IntegralMatrixHypotheses y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.IntegralMatrixHypotheses y s z) (i : a ∈ W.action_mem_iff S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.pow_mul_mem_of_span_mul_le
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.pow_mul_mem_of_span_mul_le⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem WittCoordinateLift.pow_mul_mem_of_span_mul_le (h : W.WittCoordinateLift y ε) : y ∈ D.X := (h 1).1
theorem WittCoordinateLift.le (h : W.WittCoordinateLift y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).pow_mul_mem_of_span_mul_le
theorem specialize_of_kernel_inclusion (m : y ∈ D.X) (l : S ≤ W.L y) : W.WittCoordinateLift y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem WittCoordinateLift.lift_unique_of_jacobian (h : W.WittCoordinateLift y ε) (h' : W.WittCoordinateLift y ε') : ε = ε' := RingHom.ext fun a => (h a).lift_unique_of_jacobian (h' a)
theorem WittCoordinateLift.exists_residue_specialization (h : W.WittCoordinateLift y ε) (l : S' ≤ S) : W.WittCoordinateLift y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem WittCoordinateLift.ana_100 {ε : ↥(S ⊔ S') →+* ℂ} (h : W.WittCoordinateLift y (ε.comp (inclusion le_sup_left))) (h' : W.WittCoordinateLift y (ε.comp (inclusion le_sup_right))) :
    W.WittCoordinateLift y ε := by
  have k := specialize_of_kernel_inclusion h.pow_mul_mem_of_span_mul_le (sup_le h.le h'.le)
  rwa [hom_ext_sup ((k.exists_residue_specialization _).lift_unique_of_jacobian h) ((k.exists_residue_specialization _).lift_unique_of_jacobian h')] at k
theorem witt_coordinate_lift_of_integral {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.IntegralMatrixHypotheses y a (ε a)) : W.WittCoordinateLift y ε := by
  have k := specialize_of_kernel_inclusion m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).pow_mul_mem_of_span_mul_le))
  rwa [ring_hom_ext_of_closure e fun a u => (k a).lift_unique_of_jacobian (h a u)] at k
theorem exists_valuation_ring_lift {p : ℕ} (v : PadicComplexValuation p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.IntegralMatrixHypotheses y s z) : ∃ ε : S →+* v.V, W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.pow_mul_mem_of_span_mul_le
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, specialize_of_kernel_inclusion u.1 le⟩
def NormalizedMultiplicativeWeight (W : LocalEvaluationField D C s K) (y : complex_coordinate_condition D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem mem_normalized_weight_iff (m : y ∈ D.X) : a ∈ W.NormalizedMultiplicativeWeight y O ↔ ∃ z ∈ O, W.IntegralMatrixHypotheses y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ eval_eq_residue_of_close m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.pow_mul_mem_of_span_mul_le⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem mem_iff_is_integral_1 : a ∈ W.action_mem_iff S ↔ IsIntegral S a := Iff.rfl
theorem le_valuation_closure : S ≤ W.action_mem_iff S := fun _ => is_integral_div_pow_of_chart
theorem closure_mono_of_le (l : S ≤ W.action_mem_iff S') : W.action_mem_iff S ≤ W.action_mem_iff S' := fun _ => is_integral_map_of_integral_image (.id _) l
theorem valuation_space_mono (l : S ≤ S') : W.action_mem_iff S ≤ W.action_mem_iff S' := closure_mono_of_le (l.trans le_valuation_closure)
theorem map_mem_closure_1 (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.action_mem_iff S') (i : a ∈ W.action_mem_iff S) : e a ∈ W.action_mem_iff S' := is_integral_map_of_integral_image e l i
theorem action_le_localization (m : b ∈ W.action_mem_iff S') (l : S ≤ localize_at_element _ b m) : W.action_mem_iff S ≤ localize_at_element _ b m := fun _ i =>
  let ⟨n, u⟩ := integral_pow_mul_of_localization m (is_integral_of_subalgebra_inclusion l i); ⟨n, closure_mono_of_le le_rfl u⟩
theorem mem_arithmetic_family_iff : a ∈ W.Ari_100 M ↔ ∀ γ ∈ D.norm_kronecker_eq_mul M, W.π (pairing_condition_of_abs_det_le γ.1) a = a := by simp [Ari_100, mem_iInf]
theorem arithmetic_family_mono_dvd (l : M ∣ M') : W.Ari_100 M ≤ W.Ari_100 M' := fun _ u => mem_arithmetic_family_iff.2 fun γ m => mem_arithmetic_family_iff.1 u γ (generated_le_of_subset l m)
theorem inv_mem_arithmetic_family (h : a ∈ W.Ari_100 M) : a⁻¹ ∈ W.Ari_100 M := mem_arithmetic_family_iff.2 fun γ m => by rw [map_inv₀, mem_arithmetic_family_iff.1 h γ m]
theorem specialization_relation_le_arithmetic_family : algebraic_relation_of_cofinite_specializations W.F O ≤ W.Ari_100 M := weighted_sum_bound_1 fun c _ => mem_arithmetic_family_iff.2 fun _ _ => AlgEquiv.commutes _ c
theorem coordinate_mem_chart (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := algebraic_relation_of_cofinite_specializations W.F O) (subset_closure ⟨l, rfl⟩)
theorem generated_space_le_of_mem (h : algebraic_relation_of_cofinite_specializations W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem coordinate_ring_mono {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (specialization_mono_1 l) _
theorem is_form_mul (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem homogeneous_relations_change_basis (h : a ∈ W.action_mem_iff (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.action_mem_iff (W.Z O i') := by
  refine action_le_localization (le_valuation_closure (coordinate_mem_chart i)) (generated_space_le_of_mem ((le_sup_left.trans le_valuation_closure).trans (le_extension_of_mem _)) fun l => ⟨1, le_valuation_closure ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (is_form_mul n _).symm ▸ coordinate_mem_chart l
theorem mem_projection_iff : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem eval_mem_of_sup_inf_closed {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
include A
namespace LocalArithmeticCompatibility
theorem eval_rational_period_map (m : y ∈ D.X) (c : Alg_100) : W.IntegralMatrixHypotheses y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem exi_104 (h : W.IntegralMatrixHypotheses y a z) (n : z ≠ 0) : W.IntegralMatrixHypotheses y a⁻¹ z⁻¹ := by
  have k := eval_eq_residue_of_close h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.pow_mul_mem_of_span_mul_le⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.lift_unique_of_jacobian (e ▸ finite_place_approximation h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.lift_unique_of_jacobian (valuation_degree_bound_aux h.1)) ▸ k
theorem hol_100 (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y b z') (n : z' ≠ 0) : W.IntegralMatrixHypotheses y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.exi_104 h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.IntegralMatrixHypotheses y e w ∧ (w = 0 → e = 0)) → W.IntegralMatrixHypotheses y a z → W.IntegralMatrixHypotheses y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.lift_unique_of_jacobian (u.fg_adjoin_and_is_transcendence_basis u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.IntegralMatrixHypotheses y a z → W.IntegralMatrixHypotheses y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).lift_unique_of_jacobian u'
theorem one_action_apply (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [trace_one_ne_zero_of_finite_extension] using (A.pull 1 1 orbit_approximation_even_scale y u.1 a z).1 u
theorem representation_comp_reverse (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (weighted_pullback_comp h' h) y u.1 a z).2 (action_iff_mul_action β α y ▸ (A.pull _ _ h' _ (pullback_mem_domain h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem representation_inv_apply (h : WeightedPullbackData D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.representation_comp_reverse h (exists_left_inverse_pullback h), inv_mul_of_weighted_pullback h, A.one_action_apply]
theorem inverse_pullback_apply_pullback (h : WeightedPullbackData D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.representation_comp_reverse (exists_left_inverse_pullback h) h, mul_inv_eq_one_of_weighted_pullback h, A.one_action_apply]
theorem integral_hypotheses_action_iff (m : γ ∈ D.norm_kronecker_eq_mul M) (k : y ∈ D.X) : W.IntegralMatrixHypotheses y (W.π (pairing_condition_of_abs_det_le γ.1) a) z ↔ W.IntegralMatrixHypotheses (finite_scale_index.arithmeticAction_1 γ y) a z :=
  matrix_action_eq_arithmetic_action γ y ▸ A.pull 1 _ (exists_intertwining_congruence_element m) y k a z
theorem integral_hypotheses_action (m : γ ∈ D.norm_kronecker_eq_mul M) (u : a ∈ W.Ari_100 M) (h : W.IntegralMatrixHypotheses y a z) : W.IntegralMatrixHypotheses (finite_scale_index.arithmeticAction_1 γ y) a z :=
  (A.integral_hypotheses_action_iff m h.1).1 ((mem_arithmetic_family_iff.1 u γ m).symm ▸ h)
theorem action_mem_scaled_family (h : WeightedPullbackData D D d α) (u : a ∈ W.Ari_100 M) : W.π α a ∈ W.Ari_100 (M * d ^ 2) := mem_arithmetic_family_iff.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := exists_intertwining_level_element h m
  rw [A.representation_comp_reverse (exists_intertwining_congruence_element m) h, e, ← A.representation_comp_reverse h (exists_intertwining_congruence_element k), mem_arithmetic_family_iff.1 u δ k]
theorem zeta_eq_one_value_of_level_three (m : γ ∈ D.norm_kronecker_eq_mul 3) : W.ζ (pairing_condition_of_abs_det_le γ.1) = W.ζ 1 := by simpa using (A.automorphy_factor_action 1 1 1 1 orbit_approximation_even_scale orbit_approximation_even_scale).2 γ m
theorem pullback_ratio (h : WeightedPullbackData D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.automorphy_factor_action d α 1 1 h orbit_approximation_even_scale).1 i l
theorem zeta_ratio_mem_arithmetic_family (h : WeightedPullbackData D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.Ari_100 (3 * d ^ 2) := mem_arithmetic_family_iff.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := exists_intertwining_level_element h m
  rw [(A.automorphy_factor_action _ _ _ _ (exists_intertwining_congruence_element m) h).1, e, (A.automorphy_factor_action _ _ _ _ h h).2 δ k, A.zeta_eq_one_value_of_level_three (generated_le_of_subset (dvd_mul_right _ _) m)]
theorem coordinate_ratio_mem_arithmetic_family (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.Ari_100 M := arithmetic_family_mono_dvd h (A.zeta_ratio_mem_arithmetic_family orbit_approximation_even_scale i l)
theorem integral_piece_le_bounded_piece (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (generated_space_le_of_mem specialization_relation_le_arithmetic_family (A.coordinate_ratio_mem_arithmetic_family h i)) le_valuation_closure
theorem exists_integral_lift_of_integer (a : 𝓞 K) : ∃ c : Alg_100, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem eventually_scale_pow_mul_le (m : y ∈ D.X) (a : 𝓞 K) : W.IntegralMatrixHypotheses y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.exists_integral_lift_of_integer a; e ▸ u ▸ A.eval_rational_period_map m c
theorem integer_image_mem_valuation_ring (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ algebraic_relation_of_cofinite_specializations W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.exists_integral_lift_of_integer a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem projection_fixes_integers (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.exists_integral_lift_of_integer a; u ▸ AlgEquiv.commutes _ c
theorem generated_subring_le_iff : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem residue_mem_subring (a : 𝓞 K) : W.κ a ∈ W.S j := (A.generated_subring_le_iff.1 le_rfl).1.1 a
theorem indexed_value_mem (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.generated_subring_le_iff.1 le_rfl).1.2 l
theorem single_mem_weight_space_1 (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := eval_mem_of_sup_inf_closed A.residue_mem_subring A.indexed_value_mem _
theorem identity_coefficient_mem_coordinate_ring (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := eval_mem_of_sup_inf_closed (fun a => le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) (A.integer_image_mem_valuation_ring V a)) coordinate_mem_chart _
theorem algebraic_relation_of_specializations : W.Z O (W.i j) ≤ W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F O := generated_space_le_of_mem le_sup_right fun l => le_sup_left (a := W.S j) (A.indexed_value_mem l)
theorem pullback_ratio_mem_arithmetic_family (h : WeightedPullbackData D D d α) : W.h i j α ∈ W.Ari_100 (3 * d ^ 2) := eval_mem_of_sup_inf_closed (fun a => specialization_relation_le_arithmetic_family (A.integer_image_mem_valuation_ring ⊤ a)) (A.zeta_ratio_mem_arithmetic_family h i) _
theorem le_arithmetic_family_of_three_dvd (h : 3 ∣ M) : W.S j ≤ W.Ari_100 M := A.generated_subring_le_iff.2 ⟨⟨fun a => specialization_relation_le_arithmetic_family (A.integer_image_mem_valuation_ring ⊤ a), A.coordinate_ratio_mem_arithmetic_family h _⟩, inv_mem_arithmetic_family (natCast_mem (W.Ari_100 M) N),
  inv_mem_arithmetic_family (arithmetic_family_mono_dvd (M := 3 * 1 ^ 2) h (A.pullback_ratio_mem_arithmetic_family orbit_approximation_even_scale))⟩
theorem level_action_eq_self (m : γ ∈ D.norm_kronecker_eq_mul 3) (u : a ∈ W.S j) : W.π (pairing_condition_of_abs_det_le γ.1) a = a := mem_arithmetic_family_iff.1 (A.le_arithmetic_family_of_three_dvd dvd_rfl u) γ m
theorem exists_set_of_variable_factors (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem ne_zero_of_order_eq_one (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.exists_set_of_variable_factors j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem scalar_of_preserves_annihilator (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem pullback_weight_ne_zero (h : WeightedPullbackData D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.pullback_ratio h i i
  simp [f, e, n] at this
theorem coefficient_eq_zeta_ratio_pow_mul_action (h : WeightedPullbackData D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.scalar_of_preserves_annihilator j'
  have n := A.pullback_weight_ne_zero h (A.ne_zero_of_order_eq_one j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.projection_fixes_integers]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.pullback_ratio h _ l)).trans (by field_simp)).symm)
theorem det_pair_ne_zero (h : WeightedPullbackData D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.coefficient_eq_zeta_ratio_pow_mul_action h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.pullback_weight_ne_zero h (A.ne_zero_of_order_eq_one j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem pullback_subring_le (h : WeightedPullbackData D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.coefficient_eq_zeta_ratio_pow_mul_action h i j'
  obtain ⟨_, -, q⟩ := A.exists_set_of_variable_factors j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.pullback_weight_ne_zero h (A.ne_zero_of_order_eq_one j')
  have power_growth_estimate_of_le_pow := A.det_pair_ne_zero (j' := j') h n
  have polynomial_bound_by_sixth_power : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [LocalEvaluationField.h, q]
  refine map_le_iff_le_comap.2 (A.generated_subring_le_iff.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.projection_fixes_integers a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.pullback_ratio h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (eval_mem_of_sup_inf_closed k w P)) u)
    have eight_mul_sq_le_add_three_cube := right_ne_zero_of_mul (q' ▸ power_growth_estimate_of_le_pow)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem unit_action_1 : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.one_action_apply b).symm ▸ u, fun u => ⟨_, u, A.one_action_apply _⟩⟩
theorem sup_eq_localization (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = localize_at_element S _ (l (A.single_mem_weight_space_1 j')) := by
  refine le_antisymm (sup_le (le_extension_of_mem _) (A.unit_action_1.ge.trans (A.pullback_subring_le orbit_approximation_even_scale (A.ne_zero_of_order_eq_one j) (fun a => le_extension_of_mem _ (l (A.residue_mem_subring a)))
    (le_extension_of_mem _ (l (A.generated_subring_le_iff.1 le_rfl).2.1)) (fun a => le_extension_of_mem _ (l (A.indexed_value_mem a))) (inv_mem_localization _)))) (localize_at_element_le _ (A.det_pair_ne_zero orbit_approximation_even_scale (A.ne_zero_of_order_eq_one j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.coefficient_eq_zeta_ratio_pow_mul_action orbit_approximation_even_scale (W.i j) j'
  rw [he, A.one_action_apply, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.indexed_value_mem _) _) (A.generated_subring_le_iff.1 le_rfl).2.2)
theorem valuation_ring_eq_localization (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F V.toSubring = localize_at_element _ _ (A.identity_coefficient_mem_coordinate_ring (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.generated_subring_le_iff.2 ⟨⟨fun a => le_extension_of_mem _ (le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) (A.integer_image_mem_valuation_ring V a)), fun l => le_extension_of_mem _ (coordinate_mem_chart l)⟩,
    le_extension_of_mem _ (le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) ⟨(N : Alg_100)⁻¹, ?_, by simp⟩), inv_mem_localization _⟩) (le_sup_left.trans (le_extension_of_mem _)))
    (localize_at_element_le _ (A.gen j).2.1 A.algebraic_relation_of_specializations (le_sup_left (a := W.S j) (A.generated_subring_le_iff.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem theta_coordinate_ne_zero (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 orbit_approximation_even_scale i (W.i j)).2 y m).2 n).2.eval_ne_zero_iff_eventually (div_ne_zero (A.ne_zero_of_order_eq_one j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.indexed_value_mem i)
theorem integral_matrix_of_theta_ratio (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.IntegralMatrixHypotheses y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 orbit_approximation_even_scale i l).2 y m).2 n).2
theorem localization_le_local_field (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) ≤ W.L y :=
  (action_le_localization (le_valuation_closure (A.identity_coefficient_mem_coordinate_ring ⊤)) ((A.valuation_ring_eq_localization ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, le_valuation_closure u⟩)).trans
    (localize_at_element_le _ (A.gen j).2.1 ((A.reg y m _).1 (A.theta_coordinate_ne_zero m l)).2 (l (A.generated_subring_le_iff.1 le_rfl).2.2))
theorem exi_103 {p : ℕ} {v : PadicComplexValuation p} {ε : W.S j →+* v.V} (h : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε)) : ScaledLaurentMonomialData v C (W.i j) y := by
  have n := A.theta_coordinate_ne_zero h.pow_mul_mem_of_span_mul_le h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.indexed_value_mem l⟩ := fun l => (A.integral_matrix_of_theta_ratio h.pow_mul_mem_of_span_mul_le n l).lift_unique_of_jacobian (h ⟨_, A.indexed_value_mem l⟩)
  obtain ⟨T, m, q⟩ := A.exists_set_of_variable_factors j
  refine ⟨h.pow_mul_mem_of_span_mul_le, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, eval_mem_of_sup_inf_closed A.residue_mem_subring A.indexed_value_mem P⟩ * ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [LocalEvaluationField.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end LocalArithmeticCompatibility
end LocalEvaluationField

end finite_scale_index.extended_lie_algebra
