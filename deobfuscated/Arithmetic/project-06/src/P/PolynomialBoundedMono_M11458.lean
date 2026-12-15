import P.HeightInductionHypotheses_M80866
import P.UniformErrorVojtaIndexLogPow_M45611
import P.UniformErrorAddVojtaIndex_M23771
import P.Data_M92435

noncomputable section
namespace w_arith.HeightOneArithmetic
open NumberField Module TopologicalSpace w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open w_arith.V.SchemeSetting_1 (formal_series_relation number_field_extension_condition_11)

theorem polynomial_bounded_mono_2 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : Bounded_1 e H) : Bounded_1 e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem finite_bounded_integer_mv_polynomials_1 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' h_le_7456 sta_101
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun sta_101 fun i => ⟨s i, hs.elim (low hH · i) (low h_le_7456 · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : ProperIntegralVariety k}

theorem formal_series_relation_aeval_and_value {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, formal_series_relation P.pt (τ j)) (H : MvPolynomial σ ℤ) : formal_series_relation P.pt (MvPolynomial.aeval τ H) ∧
      P.value_1 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value_1 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ formal_relation_constant _ _, ?_⟩
    rw [h, P.stalk_closed_point_to_apply]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.value_derivation_add hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing_1 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.theta_eq_base_mul_eval hp.1 (hτ j), hp.2]
    exact ⟨(localRing_1 P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem is_open_unit_locus (f : V.K) : IsOpen {x : V.X | is_unit_at x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := exists_generic_open_formal_series_relation hx.2.1
  obtain ⟨U', hU', h'⟩ := exists_generic_open_formal_series_relation hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem is_closed_divisor_support (D : V.CartierDivisor) : IsClosed D.log_has_finite_support_of_finite_ne_one :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | is_unit_at y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (is_open_unit_locus _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).exi_104.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.cartier_eqn_ne_zero x)] at unit⟩

theorem is_unit_at_generic_point {f : V.K} (h : f ≠ 0) : is_unit_at (genericPoint V.X) f :=
  ⟨h, formal_relation_generic_point _, formal_relation_generic_point _⟩

variable [NumberField k] {K D A : V.CartierDivisor} {g : ℕ}

theorem exists_projective_data (atlas : number_field_valuation_hypothesis_5) (exi_138 : valuation_comparison_condition_6) (dual : adapted_derivation_basis) (rank : number_field_valuation_approximation)
    (form : number_field_extension_condition_11) (hK : K.ExponentialIntegrabilityBounds) (hA : A.projective_measure_condition) : ∃ g, Nonempty (Data_1 K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := exi_138 k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := number_field_valuation_product_condition.exists_admissible_smul_plucker_coordinates rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz log_height_le_of_size_bound using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : Alg_102 (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := log_height_le_of_size_bound y
    exact ⟨H, ne, polynomial_bounded_mono_2 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem exists_pos_nat_norm_ne_one_and_log_eq (S : Finset (Place_1 k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.log_residue_norm := by
  let p : Place_1 k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : Place_1 k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v wed_100 => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p wed_100).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, Place_1.log_residue_norm]
    | inr _ => rfl

namespace Data_1
variable (Δ : Data_1 K D A g)

theorem is_closed_of_scheme_subset (e : ℕ) : IsClosed (Δ.exists_nonzero_poly_vanishing_on_exceptional e) := by
  refine (((is_closed_divisor_support K).union (is_closed_divisor_support D)).union (is_closed_divisor_support A)).union
    ((IsClosed.union ?_ (is_open_unit_locus _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((finite_bounded_integer_mv_polynomials_1 (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ Bounded_1 e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (is_open_unit_locus (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem exceptional_vanishing_set_ne_univ (e : ℕ) : Δ.exists_nonzero_poly_vanishing_on_exceptional e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.exists_nonzero_poly_vanishing_on_exceptional e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (is_unit_at_generic_point (K.cartier_eqn_ne_zero _))
  · exact h (is_unit_at_generic_point (D.cartier_eqn_ne_zero _))
  · exact h (is_unit_at_generic_point (A.cartier_eqn_ne_zero _))
  · exact h (generic_point_mem_open_of_mem (Δ.nonempty i).choose_spec)
  · exact h (is_unit_at_generic_point Δ.sections.1.2.1)
  · refine h (is_unit_at_generic_point fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.exists_nonzero_poly_vanishing_on_exceptional e ⊆ Δ.exists_nonzero_poly_vanishing_on_exceptional e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, polynomial_bounded_mono_2 le size, h⟩)

theorem chart_mem_and_support_avoidance_of_off {F : Type} [Field F] [Algebra k F] {P : V.FieldValuedPoint F} {e : ℕ} (off : P.pt ∉ Δ.exists_nonzero_poly_vanishing_on_exceptional e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.log_has_finite_support_of_finite_ne_one ∧ P.pt ∉ D.log_has_finite_support_of_finite_ne_one ∧ P.pt ∉ A.log_has_finite_support_of_finite_ne_one ∧
      is_unit_at P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ Exceptional_1 e' (P.value_1 ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, polynomial_bounded_mono_2 le size, fun unit => P.value_ne_zero_iff_is_unit_at_1.2 unit ?_⟩))⟩
  exact (formal_series_relation_aeval_and_value P Δ.atlas.τ (fun l => (Δ.atlas.exists_derivation_test_family 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem exists_log_scale {G : ℕ → ℕ} (exists_integral_tuple_of_valuation_bounds : vojta_conjecture G) (ε : ℝ) {h_loc_24946 number_field_log_bound legendre_parameter : V.local_model}
    (hK : K.divisor_place_condition h_loc_24946) (hD : D.divisor_place_condition number_field_log_bound) (hA : A.divisor_place_condition legendre_parameter) :
    ∃ N, Δ.vojta_estimate_condition (G g) ε h_loc_24946 number_field_log_bound legendre_parameter N := by
  obtain ⟨analytic_continuity_condition_10, map_affine_points⟩ := weierstrass_reduction_hypothesis_holds k V _ _ Δ.atlas K Δ.κ h_loc_24946 (counting_profile_condition_factorial (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨polynomial_witness_bound, packing_count⟩ := weierstrass_reduction_hypothesis_holds k V _ _ Δ.atlas D Δ.h number_field_log_bound (counting_profile_condition_factorial (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨is_double_indexing, image_mem_of_dual_frames⟩ := weierstrass_reduction_hypothesis_holds k V _ _ Δ.atlas A Δ.a legendre_parameter (counting_profile_condition_factorial (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := number_field_valuation_product_condition.affine_regular_section_bound absolute_value_extension_laws_1 (place_compatibility_holds absolute_value_extension_laws_1) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (counting_profile_condition_factorial (G g))
  refine ⟨analytic_continuity_condition_10 * (polynomial_witness_bound * (is_double_indexing * (is_double_indexing * (M * M)))), map_affine_points _, mul_left_comm polynomial_witness_bound analytic_continuity_condition_10 _ ▸ packing_count _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm polynomial_witness_bound, mul_left_comm analytic_continuity_condition_10]
    exact image_mem_of_dual_frames _
  obtain ⟨all, -, -, h_loc_8220, unit, tangent_finrank_eq_trdeg_of_adjoin_eq_top⟩ := Δ.chart_mem_and_support_avoidance_of_off off
  have small := (exists_integral_tuple_of_valuation_bounds g k V _ _ Δ.atlas Δ.size F P all).resolve_left (tangent_finrank_eq_trdeg_of_adjoin_eq_top _ le_rfl)
  choose c hc using number_field_valuation_product_condition.exists_local_reconstruction Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) h_loc_8220 unit fun w => small w _ (hc w)
  have mab_100 := (abs_le.1 (number_field_valuation_product_condition.finite_support_and_log_sum_bound absolute_value_extension_laws_1 is_double_indexing (legendre_parameter F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using image_mem_of_dual_frames 1 F P w (c w) (all _) h_loc_8220 (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (Δ.a (c w)))) = x at low mab_100
  have relation_of_vanishing_specialization : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold local_model.height_1
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg analytic_continuity_condition_10) pos.le, mul_nonneg (nonneg polynomial_witness_bound) pos.le]

theorem vojta_estimate_of_local_bounds {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : uniform_error_condition_for_place_estimates G e err)
    (hD : D.vojta_conjecture_for_places) {ε : ℝ} (pos : 0 < ε) {h_loc_24946 number_field_log_bound legendre_parameter : V.local_model} {N : ℕ+}
    (hN : Δ.vojta_estimate_condition (G g) ε h_loc_24946 number_field_log_bound legendre_parameter N) (S : Finset (Place_1 k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.FieldValuedPoint F} {B : ℕ} (off : P.pt ∉ Δ.exists_nonzero_poly_vanishing_on_exceptional (max (G g) B)) {X Y : ℝ} (last : X + vojta_place_constant S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : vojta_point_inequality h_loc_24946 number_field_log_bound legendre_parameter S ε P Y := by
  obtain ⟨all, h_loc_11699, h_loc_19214, h_loc_8220, -, tangent_finrank_eq_trdeg_of_adjoin_eq_top⟩ := Δ.chart_mem_and_support_avoidance_of_off off
  obtain ⟨R, unit, hR⟩ := exists_pos_nat_norm_ne_one_and_log_eq S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, weighted_product_le_of_bounds⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (legendre_parameter.height_1 P / finrank ℚ k) ≤
      ε * (legendre_parameter.height_1 P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize legendre_parameter.height_1 P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all h_loc_11699 h_loc_19214 h_loc_8220).resolve_left
      (tangent_finrank_eq_trdeg_of_adjoin_eq_top _ (le_max_left _ _))).resolve_left (tangent_finrank_eq_trdeg_of_adjoin_eq_top _ ((le j hj).1.trans (le_max_right _ _)))
    h_loc_24946 number_field_log_bound legendre_parameter S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold vojta_place_constant at last
  unfold vojta_point_inequality
  linarith
end Data_1

theorem vojta_place_constant_nonneg (S : Finset (Place_1 k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ vojta_place_constant S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((absolute_value_extension_laws_1 k).2.1 v 1 1).2.2.1)))
end

theorem log_pow_add_le_scaled_log_pow {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have exi_138 : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le exi_138
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 exi_138) hc,
    mul_nonneg (sub_nonneg.2 exi_138) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans exi_138) (mul_nonneg hc hx)]

theorem valuation_bound_of_vojta_and_height (atlas : number_field_valuation_hypothesis_5) (exi_138 : valuation_comparison_condition_6) (dual : adapted_derivation_basis) (rank : number_field_valuation_approximation)
    (form : number_field_extension_condition_11) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (exists_integral_tuple_of_valuation_bounds : vojta_conjecture G)
    (height_bound_of_log_estimate : uniform_error_condition_for_place_estimates G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : uniform_error_condition_for_place_estimates G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    vojta_bound_condition_1 G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨exists_projective_data atlas exi_138 dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.is_closed_of_scheme_subset e, Δ.exceptional_vanishing_set_ne_univ e⟩,
    fun ε pos h_loc_24946 number_field_log_bound legendre_parameter => ⟨Δ.exists_log_scale exists_integral_tuple_of_valuation_bounds ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * vojta_field_constant F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.vojta_estimate_of_local_bounds height_bound_of_log_estimate hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.vojta_estimate_of_local_bounds all hD pos hN S off (log_pow_add_le_scaled_log_pow B one (div_nonneg L (by positivity)) (vojta_place_constant_nonneg S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem vojta_conjecture_of_vojta_bound {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : vojta_bound_condition_1 G T) : vojta_conjecture_1 := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S h_loc_24946 number_field_log_bound legendre_parameter wK block_coordinate_index h_loc_9225 => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S h_loc_24946 number_field_log_bound legendre_parameter wK block_coordinate_index h_loc_9225 => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos h_loc_24946 number_field_log_bound legendre_parameter).1 wK block_coordinate_index h_loc_9225
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos h_loc_24946 number_field_log_bound legendre_parameter).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos h_loc_24946 number_field_log_bound legendre_parameter).2 N hN S F P _ off).2 rfl⟩

open w_arith.V.number_field_polynomial_2

theorem vojta_index_bound_mono (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : vojta_index_bound b j ≤ vojta_index_bound b' j' := by
  have tower_1 (h : ℕ) {x y : ℕ} (le : x ≤ y) : AbcStatement_1.tower_1 h x ≤ AbcStatement_1.tower_1 h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact tower_1 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open w_arith.V.SchemeSetting_1 in
theorem vojta_index_estimate : vojta_bound_condition_1 vojta_parameter_bound vojta_index_bound :=
  have atlas := arithmetic_valuation_condition_holds_4 number_field_extension_property_6 exists_affine_generators scheme_condition_holds
    (finite_place_bound_holds_1 scheme_condition_holds)
  valuation_bound_of_vojta_and_height atlas (finite_set_bound_reduction_holds (valuative_independence valuation_comparison_holds_1 exists_trace_polynomial) atlas
    absolute_value_duality_laws.dual valuation_center_exists) absolute_value_duality_laws.dual scheme_valuation_approximation number_field_extension_condition_holds vojta_index_bound_mono
    vojta_conjecture_holds.2 uniform_error_add_vojta_index uniform_error_vojta_index_log_pow

theorem vojta_conjecture_holds_1 : vojta_conjecture_1 := vojta_conjecture_of_vojta_bound vojta_index_estimate

end w_arith.HeightOneArithmetic
