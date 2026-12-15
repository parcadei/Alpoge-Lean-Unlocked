import P.ValuationNatCastEqOneOfNotDvd_M35865
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix NumberField
open E (Equ_100 embedded_point_condition)
open indexed_polynomial_row (satisfies_polynomial_system_1 Gal_100 LieFactorIsomorphism MonodromySubspaceConditions chart_valuation_level_condition root_algebra_compatibility)
open W (valuative_differential_condition)
theorem integrality_of_polynomial_integrality [PolynomialMethods.T.Sc] [PolynomialMethods.T.Sized_1 IsHypersurfacePresentation] [ReductionBounds] (field_valuation_valid : finite_scale_index.finitary_prime_condition.T.field_valuation_hypothesis) (h_arg_11609 : kernel_generator_valuation_condition_1) (hF : differential_integrality_1) : finite_scale_index.finitary_prime_condition.T.sized_field_extension_condition := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := field_valuation_valid D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  have h_loc_6893 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model hT'.le
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.definable_coordinate_bounds.1.pt.2.1
  have hN : IsLeast {N | chart_valuation_level_condition i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have lie_103 : i.N ≠ 0 := hN.1.1.ne'
  have h_finite_79 : FiniteDimensional ℚ s.L := s.definable_coordinate_bounds.1.pt.2.2.1
  have h_loc_14362 : FiniteDimensional ℚ s.L' := s.definable_coordinate_bounds.2.1.pt.2.2.1
  have exists_weighted_homogeneous_monic_relation : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.definable_coordinate_bounds.2.2
  have h_loc_5786 : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨h_loc_7761, -, h_arg_12050, h_le_3748, -⟩ := s.mul_ad_eq_zero_of_weights.1.mu
  let ContainsSpecialLinear_1 : Finset IntegralFieldRealization := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : IntegralFieldRealization, ∃ (v : PadicComplexValuation l) (h x E F hw : complex_coordinate_condition D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ ContainsSpecialLinear_1 →
      (scaled_mul_mem_filtration D.L ℂ).det ≠ 0 ∧ LocalConjugateCompatibility s.R (exists_uniform_bound_of_small_sq_integral i.h_arg_1795) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        EtaleSolution D.L v.toVal (exists_uniform_bound_of_small_sq_integral i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ ContainsSpecialLinear_1
    swap
    · exact ⟨(h_arg_11609 l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨level_ne_one, exc_100⟩ := Finset.mem_filter.1 hl
    have h_ne_zero_180 : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 level_ne_one)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => not_common_prime_divisor hN l.2 h h_ne_zero_180
    obtain ⟨m, j, k, hm, hint, h_loc_15297⟩ := exists_entry_not_dvd_of_factorization_pos hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (h_loc_5786 j k)
    obtain ⟨v, wed_100⟩ := (h_arg_11609 l).2.2 c (i.N.factorization l - 1) _ (minpoly_degree_le_finrank_sup_bound h_finite_79 h_loc_14362 exists_weighted_homogeneous_monic_relation hz) hint h_loc_15297
    rw [map_mul, valuation_nat_cast_eq_one_of_not_dvd_1 v hm, one_mul, Nat.sub_add_cancel hA] at wed_100
    have hpd := s.pd v.toVal (by have := valuation_nat_cast_eq_one_of_not_dvd_1 v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := inv_valuation_eq_prime_pow_factorization v hq.ne'
    have dif_105 : (scaled_mul_mem_filtration D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have h_loc_21403 : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have spe_100 : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have h_loc_15676 : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ h_loc_21403 (not_lt.1 hh) _
      rw [spe_100] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 exc_100
      linarith
    have hP := hC D.L D'.L ℂ (exists_uniform_bound_of_small_sq_integral i.𝔱) (exists_uniform_bound_of_small_sq_integral i.h_arg_1795) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ h_loc_7761 h_arg_12050 h_le_3748 j k h_loc_15676
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have rea_104 : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have finite_prime_condition_of_max_valuation_diff : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) h_loc_21403) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have abv_100 : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [finite_prime_condition_of_max_valuation_diff, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left wed_100 rea_104
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [spe_100, one_mul]
      exact le_of_mul_le_mul_right abv_100 hpos
    obtain ⟨c1, curve_point_vanishing_of_fiber_hypotheses, a0, ack_lower_bounds, mem_level_three_of_related⟩ := power_bounds_of_max_quotient l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨dif_105, htp, ⟨hcop, a0, ?_, hr0, c1, curve_point_vanishing_of_fiber_hypotheses, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (ack_lower_bounds.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : IntegralFieldRealization → complex_coordinate_condition D.n ℂ × complex_coordinate_condition D.n ℂ × complex_coordinate_condition D.n ℂ × complex_coordinate_condition D.n ℂ × complex_coordinate_condition D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have noe_100 : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinear_1, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine bound_of_prime_factorization_bounds lie_103 hq.ne' ContainsSpecialLinear_1 a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have level_ne_one : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, lie_103⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨level_ne_one, not_le.1 hh⟩)
  rcases ContainsSpecialLinear_1.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at noe_100
    exact noe_100.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, h_loc_11830⟩ := exists_fiber_prod_pow_ge_prod ContainsSpecialLinear_1 ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have dif_105 := (hs l₀ hl₀).1
  have hsub : ContainsSpecialLinear_1.image ty ⊆ ContainsSpecialLinear_1.image h ×ˢ (ContainsSpecialLinear_1.image x ×ˢ (ContainsSpecialLinear_1.image E ×ˢ (ContainsSpecialLinear_1.image F ×ˢ
      (ContainsSpecialLinear_1.image hw ×ˢ ContainsSpecialLinear_1.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have h_loc_577 : (ContainsSpecialLinear_1.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear_1.image h)) dif_105 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.conjugate_matrix_action_bound.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.isolate_weight_component _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_ne_zero_818 : (ContainsSpecialLinear_1.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear_1.image x)) dif_105 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨integral_matrix_realization_mono_3 c2 (hs l hl).2.1.ty.conjugate_matrix_action_bound.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.isolate_weight_component _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_loc_4252 : (ContainsSpecialLinear_1.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear_1.image hw)) dif_105 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.isolate_weight_component _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_le_8075 : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using equivariant_projection_rank_le s.R)
  have hFE : (ContainsSpecialLinear_1.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_le_8075
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have h_mem_1663 : (ContainsSpecialLinear_1.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_le_8075
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (ContainsSpecialLinear_1.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul h_loc_577 (Nat.mul_le_mul h_ne_zero_818 (Nat.mul_le_mul hFE (Nat.mul_le_mul h_mem_1663
      (Nat.mul_le_mul h_loc_4252 (card_finset_prop_le_two _)))))
  have hmem : ∀ l ∈ ContainsSpecialLinear_1.filter (fun l => ty l = ty l₀), l ∈ ContainsSpecialLinear_1 ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨level_ne_one, exc_100⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at exc_100
    exact ⟨level_ne_one, exc_100.1, exc_100.2.2.2.2.1⟩
  let τ : LocalModelCompatibility s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, ContainsSpecialLinear_1.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨hle_127, hh, h_loc_9557⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, meromorphic_data⟩, -⟩ := hs l hle_127
      refine ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, ?_⟩
      rw [← hh, ← h_loc_9557]
      exact meromorphic_data⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ ContainsSpecialLinear_1.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ ContainsSpecialLinear_1.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinear_1, l.1 ^ a l) ^ (8 * c ^ 2) := noe_100
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ ContainsSpecialLinear_1.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact h_loc_11830.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))
end finite_scale_index.finitary_prime_condition
