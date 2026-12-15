import P.ProjectiveGeneratorsTrdegBound_M34195
import P.ExistsResidueSpecialization_M35742
import P.ExistsBoundedIntegerKernelGenerators_M26155
import P.EventuallyBoundedFamilyRelationOfMemAd_M53712

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring LocalEvaluationField exists_large_orbit_image_subset
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (W : LocalEvaluationField D C s K) {p : ℕ} (v : PadicComplexValuation p) (j : Fin W.n) (𝓗 : Set (transform_compatible D.n ℚ))

def orbit_approximation (Ψ : W.F ≃+* W.F) (β β' : transform_compatible D.n ℚ) : Prop := ∃ σ y y' u u', DirectSumDecomposition v.V σ ∧ C.GaloisLevelCompatibility σ y y' u ∧ C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials β y) (trdeg_of_independent_coordinate_polynomials β' y') u' ∧
  ScaledFiltrationCompatibility u u' β β' ∧ W.AdmissibleSubobjectAction σ u Ψ
def integral_function_subring : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), orbit_approximation W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def eq_zero_of_quadratic_nonpos : Subring (𝓗 → W.F) := integral_function_subring W v 𝓗 ⊓ ⨅ β, (W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : complex_coordinate_condition D.n ℝ} {u w : ℕ → transform_compatible D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : transform_compatible D.n ℚ} {β β' : 𝓗} {γ : matrix_transformation_group D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem exists_orbit_subring_and_coefficients : q ∈ eq_zero_of_quadratic_nonpos W v j 𝓗 ↔ q ∈ integral_function_subring W v 𝓗 ∧ ∀ β, q β ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) := and_congr_right' mem_iInf
theorem mem_fixed_ring_iff : z ∈ complex_valuation_subring v ↔ ∀ σ, DirectSumDecomposition v.V σ → σ z = z := by simp [complex_valuation_subring, mem_iInf]
variable (W v) in
def killing_pairing_ne_zero : Subfield W.F := { algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, mem_fixed_ring_iff.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (mem_fixed_ring_iff.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem conjugate_period_lattice_of_dvd_2 (h : C.GaloisLevelCompatibility σ x x' w) (h' : C.GaloisLevelCompatibility σ y y' u) (c : ConjugatePeriodLattice M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : ConjugatePeriodLattice M' (w M') (u M') :=
  conjugate_period_lattice_trans (level_reduction_eq_of_congruence h m l) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 l c) (is_symm_congr (level_reduction_eq_of_congruence h' m l)))
theorem algebraic_of_cofinite_specializations {O} (m : a ∈ algebraic_relation_of_cofinite_specializations W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (algebraic_number_map_is_algebraic c).algHom (algebraMap Alg_100 W.F).toIntAlgHom
theorem mem_of_orbit_approximation (t : Stab v C e 𝓗) (h : orbit_approximation W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem jet_derivation_of_relation {r : complex_coordinate_condition D.n ℚ} (h : D.complex_structure_intertwine y *ᵥ (Rat.cast ∘ r) = 0) : fib_100.centralizes_rational_vector D y r := Complex.ofReal_injective.comp_left (by
  have := valuation_matrix_subring.P.map_matrix_mul_vec_1 Complex.ofRealHom (ad D.L ℝ y) (cartier_operator_of_perfect_field r)
  rw [valuation_matrix_subring.P.map_matrix_ad] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
include A
theorem bounded_degree_map_eq_of_sub_mem (t : W.AdmissibleSubobjectAction σ u Ψ) (m : C.GaloisLevelCompatibility σ y y' u) (k : ThresholdIndexedPath M) (h : W.RationalAndLocalMatrixData σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.field_tower_polynomial_criterion b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := exists_compatible_conjugate_point m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (conjugate_period_lattice_of_dvd_2 g m c o (dvd_mul_right _ _)) e).lift_unique_of_jacobian ((t.lv M' k' b).2 n _ _ _ _ g (conjugate_period_lattice_of_dvd_2 g m c o (dvd_mul_left _ _)) e')
theorem theta_action_eq (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (k : WeightedPullbackData D D d α) (k' : WeightedPullbackData D D d α') (m : orbit_approximation W v Ψ α α') (h : ∀ σ x x' w w' z, DirectSumDecomposition v.V σ → C.GaloisLevelCompatibility σ x x' w →
    C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α x) (trdeg_of_independent_coordinate_polynomials α' x') w' → ScaledFiltrationCompatibility w w' α α' → W.IntegralMatrixHypotheses x a z → W.IntegralMatrixHypotheses x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine bounded_degree_map_eq_of_sub_mem A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (weighted_pullback_self_iff.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (weighted_pullback_self_iff.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (eventually_analytic_orbit_relation D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' exists_ne_zero_and_nat_for_all_valuations (conjugate_period_lattice_trans (is_symm_congr (level_reduction_eq_of_congruence m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (conjugate_period_lattice_trans (((eventually_analytic_orbit_relation D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (congruent_mul_left conjugate_period_lattice_refl (is_symm_congr b)))
  exact h σ x x' w w' z c n n' g'
theorem action_fixes_subset (f : bou_100 K σ) (t : W.AdmissibleSubobjectAction σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.exists_integral_lift_of_integer a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.generated_subring_le_iff (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (eval_mem_of_sup_inf_closed k (t.fx _) _))⟩
theorem exists_identity_orbit_approximation (k : WeightedPullbackData D D d α) (m : γ ∈ D.norm_kronecker_eq_mul 3) : ∃ Ψ, orbit_approximation W v Ψ α (pairing_condition_of_abs_det_le γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := galois_compatibility_refl (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (weighted_pullback_self_iff.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (coordinate_map_mul_vec _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using conjugate_period_lattice_refl⟩, t⟩, fun a => ?_⟩
  · rw [one_matrix_action, action_iff_mul_action, matrix_action_eq_arithmetic_action]; exact galois_compatibility_refl m (pullback_mem_domain k n)
  obtain ⟨M, o, i⟩ := A.field_tower_polynomial_criterion a
  refine bounded_degree_map_eq_of_sub_mem A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.integral_hypotheses_action (mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 f).1, conjugate_period_lattice_trans (is_symm_congr (c M o.1)) b⟩) i h
theorem exists_cover_member_le (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.local_orbit_comparison T t i i0
  have is_compatible_lie_extension : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := eval_mem_of_sup_inf_closed (fun a => (A.eventually_scale_pow_mul_le m a).pow_mul_mem_of_span_mul_le) fun l => (A.integral_matrix_of_theta_ratio m n l).pow_mul_mem_of_span_mul_le
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.unit_action_1.ge.trans (A.pullback_subring_le orbit_approximation_even_scale i0
    (fun a => (A.eventually_scale_pow_mul_le m a).pow_mul_mem_of_span_mul_le) (A.exi_104 (integral_matrix_diagonal m N) is_compatible_lie_extension).pow_mul_mem_of_span_mul_le (fun l => (A.integral_matrix_of_theta_ratio m n l).pow_mul_mem_of_span_mul_le) (A.exi_104 (eval_eq_residue_of_close m _) o).pow_mul_mem_of_span_mul_le))
  have g : W.IntegralMatrixHypotheses x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.IntegralMatrixHypotheses x) (valuation_degree_bound_aux m) fun l _ _ h => (A.integral_matrix_of_theta_ratio m n l).mul h
  have := (e ▸ ((integral_matrix_diagonal m N).pow a).mul (g.pow k)).lift_unique_of_jacobian (polynomial_eval_congr_mod_maximal m _ fun j _ => eval₂_mul W.κ _ ▸ (eval_eq_residue_of_close m ⟨_, f (b j)⟩).mul (eval_eq_residue_of_close m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ is_compatible_lie_extension) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem exists_nonzero_integral_matrix (k : WeightedPullbackData D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (trdeg_of_independent_coordinate_polynomials α y)) : ∃ z ≠ 0, W.IntegralMatrixHypotheses y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.coefficient_eq_zeta_ratio_pow_mul_action k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.theta_coordinate_ne_zero m l
  have g := eval_eq_residue_of_close (pullback_mem_domain k m) ⟨_, l' (A.single_mem_weight_space_1 j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.theta_coordinate_ne_zero g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.eval_ne_zero_iff_eventually (A.gen j').2.1 (l' (A.generated_subring_le_iff.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem weighted_characteristic_integral (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.exists_unique_adic_variable_lift j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem mul_mem_of_level_three (β : 𝓗) (m : γ ∈ D.norm_kronecker_eq_mul 3) : pairing_condition_of_abs_det_le γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := exists_identity_orbit_approximation (v := v) A (t _ β.2).1 m; mem_of_orbit_approximation t h
theorem quotient_eq_of_group_mul (h : q ∈ integral_function_subring W v 𝓗) (m : γ ∈ D.norm_kronecker_eq_mul 3) (e : β'.1 = pairing_condition_of_abs_det_le γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := exists_identity_orbit_approximation (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev SubspaceDivisorData : Set (integral_function_subring W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (integral_function_subring W v 𝓗).subtype
theorem finite_subspace_divisor_data (residue_matrix_finset_property : eq_one_of_centralizer_action) : (SubspaceDivisorData W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (residue_matrix_finset_property D).2.2.1 (p ^ e) 3 exists_ne_zero_and_nat_for_all_valuations
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (integral_function_subring W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : pairing_condition_of_abs_det_le γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← matrix_cast_mul_1, inv_mul_cancel, Units.val_one, det_bound_one, one_mul]
  exact ⟨⟨α, this ▸ mul_mem_of_level_three A t β (inv_mem k)⟩, m, RingHom.ext fun q => (quotient_eq_of_group_mul A t q.2 k u).symm⟩
theorem continuous_block_family (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ eq_zero_of_quadratic_nonpos W v j 𝓗 := exists_orbit_subring_and_coefficients.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => valuation_space_mono A.algebraic_relation_of_specializations (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.GoodReductionPrime N v)
include V
theorem bounded_of_direct_sum (h : DirectSumDecomposition v.V σ) : bou_100 K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (eq_zero_of_forall_pow_dvd (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := exists_integral_derivation_extension V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem constant_mem_quadratic_family (m : a ∈ W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) : (fun _ => a) ∈ eq_zero_of_quadratic_nonpos W v j 𝓗 := exists_orbit_subring_and_coefficients.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (action_fixes_subset A (bounded_of_direct_sum A V c) h) (weighted_sum_bound_1 fun z k => h.cs z z (mem_fixed_ring_iff.1 k σ c).symm) m,
  fun _ => le_valuation_closure (sup_le_sup_left (specialization_mono_1 le_top) _ m)⟩
theorem derivative_mem_quadratic_family (reg : independent_multiples_small_span_bound) (b) (m : q ∈ eq_zero_of_quadratic_nonpos W v j 𝓗) : (fun β => W.d j b (q β)) ∈ eq_zero_of_quadratic_nonpos W v j 𝓗 := by
  refine exists_orbit_subring_and_coefficients.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((exists_orbit_subring_and_coefficients.1 m).2 β)⟩
  have k : residue_derivation_compatible Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := action_fixes_subset (j := j) A (bounded_of_direct_sum A V c) g
  have l : W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤ ≤ exists_bounded_integer_kernel_generators k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (weighted_characteristic_integral A b u)])) fun a u => derivation_eq_zero_of_algebraic_int k (algebraic_of_cofinite_specializations u)
  exact (sub_eq_zero.1 (k.hypersurface_bound_of_jacobian (A := ↥(W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((exists_orbit_subring_and_coefficients.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem bounded_generated_family_transfer (reg : independent_multiples_small_span_bound) (m : a ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤)) (h : ∀ σ y y' u Ψ, DirectSumDecomposition v.V σ → C.GaloisLevelCompatibility σ y y' u → W.AdmissibleSubobjectAction σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v) := by
  have exi_119 : a ∈ W.Ari_100 3 := mem_arithmetic_family_iff.2 fun γ k => (A.ext fun y z e => (A.integral_hypotheses_action_iff k e.1).2 (by
    have g := galois_compatibility_refl (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.field_tower_polynomial_criterion a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g conjugate_period_lattice_refl e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 orbit_approximation_even_scale
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨exi_119, valuation_space_mono (sup_le_sup_right le_sup_left _) m⟩
  refine paired_frame_bound_of_det (G := DirectSumDecomposition v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => mem_fixed_ring_iff.2) (localize_at_element_le (le_sup_left (a := W.S j) (A.single_mem_weight_space_1 j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.generated_subring_le_iff.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.isi_100 _).trans A.algebraic_relation_of_specializations) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := bounded_of_direct_sum A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, action_fixes_subset A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem kernel_row_mem (j') : (fun β => W.h (W.i j) j' β.1) ∈ eq_zero_of_quadratic_nonpos W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => constant_mem_quadratic_family A V (le_sup_left (a := W.S j) (A.residue_mem_subring _)))
    (continuous_block_family A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (residue_matrix_finset_property : eq_one_of_centralizer_action) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (reg : independent_multiples_small_span_bound) (commute_conj_iff : finite_place_condition_6)
include residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff
theorem coefficient_mem_weighted_projectors (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ weighted_projectors_mul_inverse (kernel_row_mem (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    weighted_projectors_mul_inverse (kernel_row_mem (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ weighted_projectors_mul_inverse (kernel_row_mem (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := exists_orbit_subring_and_coefficients.1 (kernel_row_mem (j := j) A t V j')
  have k : ∀ q ∈ integral_function_subring W v 𝓗, (∀ β, q β ∈ W.Ari_100 (3 * (p ^ e) ^ 2) ⊓ W.action_mem_iff (W.S j ⊔ W.pS β.1 (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤)) →
      q ∈ weighted_projectors_mul_inverse (kernel_row_mem (j := j) A t V j') := fun q m i => by
    have := (finite_subspace_divisor_data A t residue_matrix_finset_property).to_subtype
    obtain ⟨n, o⟩ := exists_uniform_denominator_power_1 (L := W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤)) (h := fun b : SubspaceDivisorData W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans le_valuation_closure) (inf_le_right.trans (valuation_space_mono A.algebraic_relation_of_specializations)) o⟩)
    exact ⟨n, exists_orbit_subring_and_coefficients.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ integral_function_subring W v 𝓗 := fun a b Ψ β β' m => theta_action_eq A eventually_analytic_orbit_relation (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (commute_conj_iff _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (bounded_of_direct_sum A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => theta_action_eq A eventually_analytic_orbit_relation (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((map_weighted_eval_sum_iff Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (bounded_of_direct_sum A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (action_fixes_subset A (bounded_of_direct_sum A V c) o a m ▸
    (o.lv 3 exists_ne_zero_and_nat_for_all_valuations a).2 (A.le_arithmetic_family_of_three_dvd dvd_rfl m) _ _ _ _ n' conjugate_period_lattice_refl ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem exists_transform_factorization (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ eq_zero_of_quadratic_nonpos W v j 𝓗, ∀ z, W.IntegralMatrixHypotheses y (q β) z → W.IntegralMatrixHypotheses y (q β') z)
    (e : trdeg_of_independent_coordinate_polynomials (D' := D) β.1 y = trdeg_of_independent_coordinate_polynomials β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := exists_cover_member_le A (pullback_mem_domain k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, wei_121, tez_100⟩ := exists_nonzero_integral_matrix A k m l l'
  have u := (coefficient_mem_weighted_projectors (j := j) A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n wei_121)
    ((h _ o _ ((tez_100.pow n).mul (c1 a b))).lift_unique_of_jacobian (((h _ (kernel_row_mem A t V j') _ tez_100).pow n).mul (curve_point_vanishing_of_fiber_hypotheses a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    localize_at_element_le tez_100.pow_mul_mem_of_span_mul_le (A.det_pair_ne_zero k (A.ne_zero_of_order_eq_one j)) le_rfl (A.exi_104 tez_100 wei_121).pow_mul_mem_of_span_mul_le ⟨n, A.localization_le_local_field m l ((exists_orbit_subring_and_coefficients.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| IntegralMatrixHypotheses.lift_unique_of_jacobian
    (polynomial_eval_congr_mod_maximal m Finset.univ fun r _ => (eval_eq_residue_of_close m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [valuation_degree_bound_aux m, finite_place_approximation m])
  have E : W.E j y * intermediate_field_of_polynomial_hypotheses (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← matrix_lift_mul_2, ← mul_assoc, mul_inv_eq_one_of_weighted_pullback k,
      one_mul, c2, e, integer_ring_criterion_of_saturation]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (specialize_of_kernel_inclusion m l)
  have := (residue_matrix_finset_property D).2.2.2 _ _ (weighted_pullback_comp (exists_left_inverse_pullback k) k') (fun r x n => jet_derivation_of_relation (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← mul_inv_eq_one_of_weighted_pullback k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from valuation_matrix_subring.P.map_matrix_mul_vec_1 (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.IntegralMatrixHypotheses y r r := fun r => by simpa using A.eval_rational_period_map m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).lift_unique_of_jacobian (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (exists_orbit_subring_and_coefficients.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : complex_coordinate_condition D.n ℚ => (x i : W.F)) (((eventually_analytic_orbit_relation D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => le_valuation_closure (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, inv_mul_of_weighted_pullback k, one_mulVec]
theorem coefficient_property_of_finite_expansion (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ eq_zero_of_quadratic_nonpos W v j 𝓗, ∀ z, W.IntegralMatrixHypotheses y (q β) z → W.IntegralMatrixHypotheses y (q β') z) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, β'.1 = pairing_condition_of_abs_det_le γ.1 * β.1 := by
  have n := A.theta_coordinate_ne_zero m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (pullback_mem_domain (t _ β.2).1 m) _ (pullback_mem_domain (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (continuous_block_family A t i) _ ((k β i).2 n).1).lift_unique_of_jacobian ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, exists_transform_factorization (β := ⟨_, mul_mem_of_level_three A t β g⟩) A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff m l (fun q o z => 
    (quotient_eq_of_group_mul (β' := ⟨_, mul_mem_of_level_three A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← matrix_action_eq_arithmetic_action, ← action_iff_mul_action])⟩
omit A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff in
structure ConstantSectionPresentation (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  exists_unique_adic_variable_lift : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ weighted_projectors_mul_inverse m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ weighted_projectors_mul_inverse m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ weighted_projectors_mul_inverse m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.WittCoordinateLift y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.IntegralMatrixHypotheses y (q.1 β') (z q)) ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, β'.1 = pairing_condition_of_abs_det_le γ.1 * β
theorem exists_uniform_fixed_space_bounds (integral_ring_principle : valuation_derivative_bound_1) (valuation_differential_condition_holds : etale_and_finite_of_bounded_monic_relations) (pt : ThetaDivisionTower) : ∃ Q μ G, ConstantSectionPresentation (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (finite_subspace_divisor_data A t residue_matrix_finset_property).fintype
  let μ : ↥(W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) →+* eq_zero_of_quadratic_nonpos W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => constant_mem_quadratic_family A V a.2
  let pr : SubspaceDivisorData W v 𝓗 → eq_zero_of_quadratic_nonpos W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have is_integrally_closed_mv_polynomial_fin : ∀ b q, pr b q ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (exists_orbit_subring_and_coefficients.1 q.2).2 β
  have c : ∀ q n, (exists_computable_bound (pr · q)).coeff n ∈ W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v) := fun q n => bounded_generated_family_transfer A V reg (linear_transfer_mem_ideal (is_integrally_closed_mv_polynomial_fin · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : SubspaceDivisorData W v 𝓗, Ψ.toRingHom.comp b.1 ∈ SubspaceDivisorData W v 𝓗 from coeff_fixed_of_injective_reindexing (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := exists_compatible_conjugate_point b three_pos dvd_rfl (pullback_mem_domain (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (eventually_analytic_orbit_relation D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : orbit_approximation W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', mem_of_orbit_approximation t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.exists_unique_adic_variable_lift j).2.2.2.1, ((A.exists_unique_adic_variable_lift j).2.1.dt a b).1]; split_ifs <;> rfl
  have scaled_product_le : ∀ b, ∀ a ∈ killing_pairing_ne_zero W v, W.d j b a = 0 := fun b a m => derivation_eq_zero_of_algebraic_int (residue_derivation_compatible_id _) (algebraic_of_cofinite_specializations m)
  have e0 := derivation_criterion_over_subfield integral_ring_principle (killing_pairing_ne_zero W v) (A.exists_unique_adic_variable_lift j).1 dt scaled_product_le
  have exists_unique_adic_variable_lift := valuation_differential_condition_holds _ _ _ _ μ pr _ _ _ _ (killing_pairing_ne_zero W v) _ e0 dt scaled_product_le e i (fun b q => ⟨⟨_, derivative_mem_quadratic_family A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (map_pow_and_aeval_of_map_mul_right e i c q).imp fun _ h => h.1
  have definable_coordinate_bounds : ∀ y (z : eq_zero_of_quadratic_nonpos W v j 𝓗 →+* ℂ), W.WittCoordinateLift y (z.comp μ) → ∃ β, ∀ q, W.IntegralMatrixHypotheses y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := coordinate_derivative_of_simple_root e i c h.le (fun b q => A.localization_le_local_field h.pow_mul_mem_of_span_mul_le (le_sup_left.trans h.le) (is_integrally_closed_mv_polynomial_fin b q)) (W.ev y) z (h.lift_unique_of_jacobian (specialize_of_kernel_inclusion h.pow_mul_mem_of_span_mul_le _))
    exact ⟨β, fun q => ⟨h.pow_mul_mem_of_span_mul_le, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, continuous_block_family A t l⟩, fun _ _ => rfl, exists_unique_adic_variable_lift, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => derivative_mem_quadratic_family A V reg b,
    fun j' => ⟨_, coefficient_mem_weighted_projectors A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := exists_primitive_residue_multiple i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.localization_le_local_field m l ((exists_orbit_subring_and_coefficients.1 q.2).2 β), fun z h => let ⟨β, k⟩ := definable_coordinate_bounds y z h; ⟨β, fun β' => ⟨fun k' =>
      coefficient_property_of_finite_expansion A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff m l fun q o w f => (k ⟨q, o⟩).lift_unique_of_jacobian f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (quotient_eq_of_group_mul A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have h_loc_10895 : ∀ y ∈ D.X, algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v) ≤ W.L y := fun y m => weighted_sum_bound_1 fun c _ => (A.eval_rational_period_map m c).pow_mul_mem_of_span_mul_le
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := killing_pairing_ne_zero W v) (f := μ.comp (inclusion le_sup_right)) (exists_unique_adic_variable_lift.2.finiteType.comp (by
    have := (etale_finite_type e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (killing_pairing_ne_zero W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (h_loc_10895 x m))) n
  have a' : ∀ y ∈ D.X, W.WittCoordinateLift y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.eval_rational_period_map m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.eval_rational_period_map o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.exists_integral_lift_of_integer r
    subst f
    exact (a' x m ⟨_, c, mem_fixed_ring_iff.2 fun σ h => bounded_of_direct_sum A V h c.1 (g ▸ (r : K).2), g'.symm⟩).lift_unique_of_jacobian (A.eventually_scale_pow_mul_le m r)
  obtain ⟨β, k⟩ := definable_coordinate_bounds y z (o.ana_100 (a' y o.pow_mul_mem_of_span_mul_le))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (pullback_mem_domain (t _ β.2).1 o.pow_mul_mem_of_span_mul_le) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.pow_mul_mem_of_span_mul_le
  have n := A.theta_coordinate_ne_zero o.pow_mul_mem_of_span_mul_le o.le
  exact (div_eq_zero_iff.1 (((g n).1.lift_unique_of_jacobian (k ⟨_, continuous_block_family A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem tendsto_padic_of_pow_dvd_sub (integral_ring_principle : valuation_derivative_bound_1) (valuation_differential_condition_holds : etale_and_finite_of_bounded_monic_relations) (pt : ThetaDivisionTower) : measure_coordinate_condition := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := exists_uniform_fixed_space_bounds (j := j) A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff integral_ring_principle valuation_differential_condition_holds pt
  refine ⟨Q, μ, G, h.mu, h.exists_unique_adic_variable_lift.1, h.exists_unique_adic_variable_lift.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := exists_uniform_denominator_power_1 (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
