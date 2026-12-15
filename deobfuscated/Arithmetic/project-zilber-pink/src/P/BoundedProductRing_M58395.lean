import P.ProjectiveGeneratorsTrdegBound_M34195
import P.ExistsResidueSpecialization_M35742
import P.EventuallyBoundedFamilyRelationOfMemAd_M53712

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.box_residue
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : transform_compatible D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : PadicComplexValuation p} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem etale_comp_3 {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem eq_zero_of_forall_pow_dvd (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem ordered_family_iso_map {n : ℕ} {P : valuation_matrix_subring.BoundedMatrixComparison R s.N n} {𝒬} {φ : R →+* R'} {g} (h : valuation_matrix_subring.OrderedFamilyIso P 𝒬 φ g) (η : R' →+* R'') :
    valuation_matrix_subring.OrderedFamilyIso P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (valuation_matrix_subring.P.matrix_relation_combine_map (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [valuation_matrix_subring.matrix_relation_combine, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, valuation_matrix_subring.P.parabolic_matrix_map, valuation_matrix_subring.BoundedMatrixComparison.ad, valuation_matrix_subring.P.map_matrix_relation_combine] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, valuation_matrix_subring.exists_subst_hom_preserving_constant, valuation_matrix_subring.exists_subst_hom_preserving_constant, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem representation_mul_inv {n : ℕ} {P : valuation_matrix_subring.BoundedMatrixComparison R N n} (ok : P.AffineRelationSystem) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : valuation_matrix_subring.matrix_relation_combine P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (valuation_matrix_subring.matrix_relation_combine P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [valuation_matrix_subring.matrix_relation_combine, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have lie_hom_of_commutator : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.transfer_invariant_valuation_predicate.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.translated_coordinate_estimate i b
  have e := congrArg (P.d i) (congrFun lie_hom_of_commutator b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def e721402 (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem map_symm_apply_1 {f : W.F →+* W.F} (a : S.map f) : f ((e721402 S f).symm a) = a := congrArg Subtype.val ((e721402 S f).apply_symm_apply a)
theorem etale_inclusion_of_etale_map {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (e721402 S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (map_symm_apply_1 a)).symm]
  exact etale_comp_3 (.of_bijective (e721402 S f).symm.bijective) t

theorem congruent_of_common_inverse {n : ℕ} {a b c : transform_compatible n ℤ} (h : ConjugatePeriodLattice M (a * b) 1) (h' : ConjugatePeriodLattice M (b * c) 1) : ConjugatePeriodLattice M a c := by
  have := conjugate_period_lattice_trans (is_symm_congr (congruent_mul_left (conjugate_period_lattice_refl (A := a)) h')) (mul_assoc a b c ▸ congruent_mul_left h (conjugate_period_lattice_refl (A := c)))
  rwa [mul_one, one_mul] at this
theorem exists_inverse_conjugate_lattice (h : C.GaloisLevelCompatibility σ y y' u) (m : 0 < M) : ∃ u', C.GaloisLevelCompatibility σ.symm y' y u' ∧ ConjugatePeriodLattice M (u' M * u M) 1 ∧ ConjugatePeriodLattice M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, conjugate_period_lattice_trans (congruent_mul_left (is_symm_congr (congruent_of_common_inverse (c M m) (b M m))) conjugate_period_lattice_refl) (c M m)⟩
theorem exists_compatible_filtration (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (k : WeightedPullbackData D D d α) (h : C.GaloisLevelCompatibility σ y y' u) (e : M' * d ^ 2 ∣ M) (L : ThresholdIndexedPath M') (m : 0 < M) (c : ConjugatePeriodLattice M (u M) 1) :
    ∃ u', C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials α y') u' ∧ ScaledFiltrationCompatibility u u' α α ∧ ConjugatePeriodLattice M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (weighted_pullback_self_iff.1 k).2.2.2.2.1
  have := congruent_mul_left (conjugate_period_lattice_refl (A := B)) (is_symm_congr (conjugate_period_lattice_trans (level_reduction_eq_of_congruence h m e) (conjugate_period_lattice_of_dvd_1 e c)))
  exact (eventually_analytic_orbit_relation D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L conjugate_period_lattice_refl (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem algebraic_number_is_algebraic (c : Alg_100) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem direct_sum_symm (h : DirectSumDecomposition V σ) : DirectSumDecomposition V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem direct_sum_trans {τ} (h : DirectSumDecomposition V σ) (h' : DirectSumDecomposition V τ) : DirectSumDecomposition V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def BoundedProductRing : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice M (u M) 1 ∧ W.AdmissibleSubobjectAction σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem action_fixed_of_level_compatibility : a ∈ BoundedProductRing W M σ ↔ ∀ Ψ y y' u, C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → W.AdmissibleSubobjectAction σ u Ψ → Ψ a = a := by
  simp only [BoundedProductRing, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem inv_mem_bounded_product_ring (h : a ∈ BoundedProductRing W M σ) : a⁻¹ ∈ BoundedProductRing W M σ := action_fixed_of_level_compatibility.2 fun Ψ y y' u b c e => by rw [map_inv₀, action_fixed_of_level_compatibility.1 h Ψ y y' u b c e]
theorem approx (P : W.GoodReductionPrime N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem generation_bounds_of_intermediate_field (o : W.NumberFieldGenerationBounds O M i S) (ST : S ≤ T) (iterated_bound_of_le : T ≤ W.Ari_100 M) (growth_coordinate_locus : b ∈ W.Ari_100 M) (symmetric_shear_conjugation : b ≠ 0) (h_loc_384 : b ∈ W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F O))
    (gi : b⁻¹ ∈ W.action_mem_iff (T ⊔ algebraic_relation_of_cofinite_specializations W.F O)) (hT : ∀ U, W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.NumberFieldGenerationBounds O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.action_mem_iff (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); mem_iff_is_integral_1.2 (.of_pow n.succ_pos (mem_iff_is_integral_1.1 (mul_one (h ^ _) ▸ e)))
  have exists_square_decomposition_of_quartic := action_le_localization hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans le_valuation_closure).trans (le_extension_of_mem hI)))
  obtain ⟨m, hm⟩ := exists_square_decomposition_of_quartic h_loc_384
  have h1 := mul_mem hI hm
  have hi' := valuation_space_mono (sup_le_sup_right ST _) hi
  refine ⟨L, iterated_bound_of_le, _, mul_mem hL (mul_mem (pow_mem hL m) growth_coordinate_locus), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) symmetric_shear_conjugation), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (localize_at_element _ _ h1) (exists_square_decomposition_of_quartic.trans (localize_at_element_le hI h0 (le_extension_of_mem h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ symmetric_shear_conjugation]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem completion_limit_of_lie_relations (e : W.F →+* W.F) (c : ∀ a ∈ algebraic_relation_of_cofinite_specializations W.F O, e a ∈ algebraic_relation_of_cofinite_specializations W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.action_mem_iff (W.Z O i)) :
    e a ∈ W.action_mem_iff (W.Z O i) := map_mem_closure_1 e (generated_space_le_of_mem (S := (W.action_mem_iff (W.Z O i)).comap e) (fun a m => le_valuation_closure (le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) (c a m)))
      fun l => Subring.mem_comap.2 (le_valuation_closure ((f i l).symm ▸ coordinate_mem_chart l))) h
theorem action_and_inverse_preserve_algebraic_relations (t : W.AdmissibleSubobjectAction σ u Ψ) (h : DirectSumDecomposition V σ) : ∀ a ∈ algebraic_relation_of_cofinite_specializations W.F V.toSubring, Ψ a ∈ algebraic_relation_of_cofinite_specializations W.F V.toSubring ∧ Ψ.symm a ∈ algebraic_relation_of_cofinite_specializations W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := mem_top_specializations_iff.1 n
  refine ⟨t.cs c (sq_le_sum_norm_pow_sq σ c) rfl ▸ derivation_variable_mem_supported ((h _ (algebraic_number_is_algebraic c)).2 m), ?_⟩
  rw [← t.cs (sq_le_sum_norm_pow_sq σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact derivation_variable_mem_supported ((direct_sum_symm h _ (algebraic_number_is_algebraic c)).2 m)

variable (A : W.LocalArithmeticCompatibility H N)
include A
theorem algebraic_of_mem_number_field {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem bounded_parameters_of_good_reduction (P : W.GoodReductionPrime N v) (h : DirectSumDecomposition v.V σ) : bou_100 K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (eq_zero_of_forall_pow_dvd (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (algebraic_of_mem_number_field A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (algebraic_of_mem_number_field A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem bounded_parameters_of_absolute_values (e : W.S j ≤ S) (h : W.absolute_value_profile_condition S σ) : bou_100 K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.exists_integral_lift_of_integer b; x ▸ h c (z ▸ e (A.residue_mem_subring b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem exists_cone_evaluation_witness (h : bou_100 K σ) (m : y ∈ D.X) : ∃ y' u, C.GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice 3 (u 3) 1 := (C.ex 3 σ exists_ne_zero_and_nat_for_all_valuations.1 exists_ne_zero_and_nat_for_all_valuations.2 (h _ A.fin.2.1)).1 y m
theorem admissible_action_fixes_integers (h : bou_100 K σ) (t : W.AdmissibleSubobjectAction σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.exists_integral_lift_of_integer a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem agree_on_generated_set (h : bou_100 K σ) (t : W.AdmissibleSubobjectAction σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.generated_subring_le_iff.2 ⟨⟨admissible_action_fixes_integers A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (eval_mem_of_sup_inf_closed (S := Ψ.toRingHom.eqLocus (.id _)) (admissible_action_fixes_integers A h t) (t.fx _) _))⟩
theorem level_monodromy_comparison (h : bou_100 K σ) (L : ThresholdIndexedPath M) (m : a ∈ W.Ari_100 M) (r : a ∈ BoundedProductRing W M σ) : W.RationalAndLocalMatrixData σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k conjugate_period_lattice_refl e
  rwa [action_fixed_of_level_compatibility.1 r Ψ y y' u k c t] at this
theorem bounded_product_ring_of_embedding (L : ThresholdIndexedPath M) (m : a ∈ W.Ari_100 M) (r : W.RationalAndLocalMatrixData σ M 1 a a) : a ∈ BoundedProductRing W M σ := action_fixed_of_level_compatibility.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := exists_compatible_conjugate_point k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (conjugate_period_lattice_trans c' c) e).lift_unique_of_jacobian ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.GoodReductionPrime N v)
include P
theorem bounded_parameter_of_valuation_or_decomposition (e : W.S j ≤ S) (h : W.absolute_value_profile_condition S σ ∨ DirectSumDecomposition v.V σ) : bou_100 K σ := h.elim (bounded_parameters_of_absolute_values A e) (bounded_parameters_of_good_reduction A P)
theorem etale_chart_extension_intermediate (r : W.EtaleChartExtension v.V M j S) (ST : S ≤ T) (exists_unique_adic_variable_lift : (inclusion ST).Etale) (o : W.NumberFieldGenerationBounds v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.absolute_value_profile_condition T σ ∨ DirectSumDecomposition v.V σ → S ≤ BoundedProductRing W M σ → T ≤ BoundedProductRing W M σ) : W.EtaleChartExtension v.V M j T :=
  ⟨r.le.trans ST, etale_comp_3 r.exists_unique_adic_variable_lift exists_unique_adic_variable_lift, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.germ_rigidity_of_local_constancy σ).1 fun c m => h c (ST m),
    fun h _ m => level_monodromy_comparison A (bounded_parameter_of_valuation_or_decomposition A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => bounded_product_ring_of_embedding A o.1 (r.exists_finite_valuation_neighborhood.2.1 n)
      ((r.germ_rigidity_of_local_constancy σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem etale_chart_extension_localization (r : W.EtaleChartExtension v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.EtaleChartExtension v.V M j (localize_at_element S b m) :=
  etale_chart_extension_intermediate A P r (le_extension_of_mem m) (etale_inclusion_of_localization m n rfl _) (generation_bounds_of_intermediate_field r.exists_finite_valuation_neighborhood (le_extension_of_mem m) (localize_at_element_le m n r.exists_finite_valuation_neighborhood.2.1 (inv_mem_arithmetic_family (r.exists_finite_valuation_neighborhood.2.1 m))) (r.exists_finite_valuation_neighborhood.2.1 m) n
    (le_valuation_closure (le_sup_left (a := S) m)) (le_valuation_closure (le_sup_left (a := localize_at_element S b m) (inv_mem_localization m))) fun _ e i => localize_at_element_le m n ((le_sup_left.trans le_valuation_closure).trans e) i)
    fun _ _ e => localize_at_element_le m n e (inv_mem_bounded_product_ring (e m))
omit A in
theorem valuation_eq_one_1 : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem exists_etale_chart_extension : W.EtaleChartExtension v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.isi_100 _).trans A.algebraic_relation_of_specializations, ⟨exists_ne_zero_and_nat_for_all_valuations, A.le_arithmetic_family_of_three_dvd dvd_rfl, _, A.le_arithmetic_family_of_three_dvd dvd_rfl (A.single_mem_weight_space_1 j), (A.gen j).2.1,
    le_valuation_closure (le_sup_left (a := W.S j) (A.generated_subring_le_iff.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.valuation_ring_eq_localization v.V (valuation_eq_one_1 P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact le_valuation_closure (mul_mem (A.identity_coefficient_mem_coordinate_ring v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, exists_cone_evaluation_witness A (bounded_parameters_of_absolute_values A le_rfl h) m⟩, fun h _ m => level_monodromy_comparison A (bounded_parameter_of_valuation_or_decomposition A P le_rfl h) exists_ne_zero_and_nat_for_all_valuations
    (A.le_arithmetic_family_of_three_dvd dvd_rfl m) (action_fixed_of_level_compatibility.2 fun _ _ _ _ _ _ t => agree_on_generated_set A (bounded_parameter_of_valuation_or_decomposition A P le_rfl h) t m)⟩⟩
end finite_scale_index.extended_lie_algebra.box_residue
