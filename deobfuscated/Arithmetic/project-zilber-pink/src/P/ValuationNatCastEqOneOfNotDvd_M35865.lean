import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M43630

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix NumberField
open E (Equ_100 embedded_point_condition)
open indexed_polynomial_row (satisfies_polynomial_system_1 Gal_100 LieFactorIsomorphism MonodromySubspaceConditions chart_valuation_level_condition root_algebra_compatibility)
open W (valuative_differential_condition)

theorem integral_matrix_realization_mono_3 {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {c c' : ℕ} {h : complex_coordinate_condition n K}
    (hc : c ≤ c') (hz : IntegralMatrixRealization L c h) : IntegralMatrixRealization L c' h := by
  unfold IntegralMatrixRealization at *
  rw [eq_top_iff, ← hz]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem equivariant_projection_rank_le {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) :
    R.m ≤ n := by
  have li : LinearIndependent K R.z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (R.π i).mulVecLin hg
    rw [map_sum, map_zero] at h1
    simp only [map_smul, Matrix.mulVecLin_apply] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(R.proj_comp_smul_add j).2.2.1 i (Ne.symm hj), smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), (R.proj_comp_smul_add i).2.1] at h1
    exact (smul_eq_zero.1 h1).resolve_right (R.proj_comp_smul_add i).1
  have := li.fintype_card_le_finrank
  simpa using this

theorem card_finset_prop_le_two (s : Finset Prop) : s.card ≤ 2 := by
  classical
  have : s ⊆ {True, False} := fun p _ => by
    rcases Classical.propComplete p with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem is_integral_nat_cast_complex (m : ℕ) : IsIntegral ℤ (m : ℂ) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (m : ℤ)))

theorem power_bounds_of_max_quotient {l r : ℝ} (l1 : 1 < l) (tendsto_inv_pow_at_top_zero : 0 < r) {c k : ℕ} (c2 : 2 ≤ c) (hk : 1 ≤ k)
    (hK : r ^ (2 * c ^ 2) * l ^ k ≤ 1) {a : ℕ} (ha : a = max 1 (k / (4 * c ^ 2))) :
    r * l ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l ^ a ≤ 1 ∧ 0 < a ∧ a ≤ k ∧ k < 4 * c ^ 2 * (a + 1) := by
  have m0 : 0 < 4 * c ^ 2 := by positivity
  have hdm := Nat.div_add_mod k (4 * c ^ 2)
  have orbit_height := Nat.mod_lt k m0
  have matrix_submodule_bound_combined := Nat.div_le_self k (4 * c ^ 2)
  have a1 : 1 ≤ a := by rw [ha]; exact le_max_left _ _
  have ack_lower_bounds : a ≤ k := by rw [ha]; exact max_le hk matrix_submodule_bound_combined
  have ta : k / (4 * c ^ 2) ≤ a := by rw [ha]; exact le_max_right _ _
  have mem_level_three_of_related : k < 4 * c ^ 2 * (a + 1) := by
    have : 4 * c ^ 2 * (k / (4 * c ^ 2)) ≤ 4 * c ^ 2 * a := Nat.mul_le_mul_left _ ta
    nlinarith
  have key : 2 * c ^ 2 * (2 * a - 2) < k := by
    rcases Nat.eq_zero_or_pos (k / (4 * c ^ 2)) with h0 | h0
    · have : a = 1 := by rw [ha, h0]; rfl
      subst this; simp; omega
    · have e : a = k / (4 * c ^ 2) := by rw [ha]; exact max_eq_right h0
      have hx : 2 * a - 2 + 2 = 2 * a := by omega
      have h5 : 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 4 * c ^ 2 * a := by
        calc 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 2 * c ^ 2 * (2 * a - 2 + 2) := by ring
          _ = 2 * c ^ 2 * (2 * a) := by rw [hx]
          _ = 4 * c ^ 2 * a := by ring
      rw [← e] at hdm
      omega
  have transcendence_basis_specialization_step : (1 : ℝ) < l ^ k := one_lt_pow₀ l1 (by omega)
  have exists_finite_level_representatives : 0 < r ^ (2 * c ^ 2) := pow_pos tendsto_inv_pow_at_top_zero _
  have r1 : r < 1 := by
    by_contra h
    have : 1 ≤ r ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    nlinarith
  refine ⟨?_, ?_, a1, ack_lower_bounds, mem_level_three_of_related⟩
  · by_contra h
    have h2 : 1 ≤ (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    have h3 : l ^ (2 * c ^ 2 * (2 * a - 2)) < l ^ k := pow_lt_pow_right₀ l1 key
    have e : (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) = r ^ (2 * c ^ 2) * l ^ (2 * c ^ 2 * (2 * a - 2)) := by
      rw [mul_pow, ← pow_mul, mul_comm (2 * a - 2)]
    rw [e] at h2
    nlinarith [mul_lt_mul_of_pos_left h3 exists_finite_level_representatives]
  · have hc3 : 2 * c ^ 2 ≤ c ^ 3 := by
      calc 2 * c ^ 2 ≤ c * c ^ 2 := Nat.mul_le_mul_right _ c2
        _ = c ^ 3 := by ring
    have h4 : r ^ c ^ 3 ≤ r ^ (2 * c ^ 2) := pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le r1.le hc3
    have h5 : l ^ a ≤ l ^ k := pow_le_pow_right₀ l1.le ack_lower_bounds
    calc r ^ c ^ 3 * l ^ a ≤ r ^ (2 * c ^ 2) * l ^ k := mul_le_mul h4 h5 (by positivity) exists_finite_level_representatives.le
      _ ≤ 1 := hK

theorem valuation_nat_cast_eq_padic_norm {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) (m : ℕ) : v.ν (m : ℂ) = ‖(m : ℚ_[l])‖ := by
  rw [← v.nm, map_natCast v.κ]

theorem valuation_nat_cast_eq_one_of_not_dvd_1 {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) {m : ℕ} (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  rw [valuation_nat_cast_eq_padic_norm, show (m : ℚ_[l]) = ((m : ℚ) : ℚ_[l]) from (Rat.cast_natCast m).symm,
    Padic.eq_padicNorm, (padicNorm.nat_eq_one_iff m).2 h]
  simp

theorem inv_valuation_eq_prime_pow_factorization {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) {q : ℕ} (hq : q ≠ 0) :
    (v.ν (q : ℂ))⁻¹ = (l : ℝ) ^ (q.factorization l) := by
  rw [valuation_nat_cast_eq_padic_norm, show (q : ℚ_[l]) = ((q : ℚ) : ℚ_[l]) from (Rat.cast_natCast q).symm,
    Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq), padicValRat.of_nat,
    ← Nat.factorization_def q Fact.out]
  push_cast
  rw [_root_.zpow_neg, inv_inv, zpow_natCast]

theorem not_common_prime_divisor {D D' : IsHypersurfacePresentation} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | chart_valuation_level_condition ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (h_le_4437 : l ∣ Q) (h_ne_zero_180 : l ∣ N) : False := by
  obtain ⟨⟨hpos, j, hj⟩, stable_subspace_of_commuting_span⟩ := hN
  obtain ⟨N', rfl⟩ := h_ne_zero_180
  obtain ⟨Q', rfl⟩ := h_le_4437
  have hN' : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hmem : chart_valuation_level_condition ψ (l * Q') N' := ⟨hN', j + 1, fun a b => by
    have h := hj a b
    have e : (((N' * (l * Q') ^ (j + 1) : ℕ) : ℂ) • ψ) a b =
        (Q' : ℂ) * ((((l * N') * (l * Q') ^ j : ℕ) : ℂ) • ψ) a b := by
      simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact (is_integral_nat_cast_complex Q').mul h⟩
  have h1 : l * N' ≤ N' := stable_subspace_of_commuting_span hmem
  have h2 : 2 * N' ≤ l * N' := Nat.mul_le_mul_right _ hl.two_le
  linarith

theorem exists_entry_not_dvd_of_factorization_pos {D D' : IsHypersurfacePresentation} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | chart_valuation_level_condition ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (h_le_4437 : ¬ l ∣ Q) (hA : 1 ≤ N.factorization l) :
    ∃ (m : ℕ) (a : Fin D'.n) (b : Fin D.n), ¬ l ∣ m ∧
      IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1 + 1) * ((m : ℂ) * ψ a b)) ∧
      ¬ IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1) * ((m : ℂ) * ψ a b)) := by
  obtain ⟨⟨hpos, j, hj⟩, stable_subspace_of_commuting_span⟩ := hN
  have hNM : l ^ N.factorization l * (N / l ^ N.factorization l) = N := Nat.ordProj_mul_ordCompl_eq_self N l
  have h_le_912 : ¬ l ∣ N / l ^ N.factorization l := Nat.not_dvd_ordCompl hl hpos.ne'
  generalize N / l ^ N.factorization l = M at hNM h_le_912
  generalize valuation_test_element : N.factorization l = A at hNM hA ⊢
  have first_period_eq : 0 < M := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hNM; omega)
  have hll : l * l ^ (A - 1) = l ^ A := by rw [← pow_succ']; congr 1; omega
  have hlt : l ^ (A - 1) * M < N := by
    rw [← hNM, ← hll, mul_assoc]
    have : 0 < l ^ (A - 1) * M := Nat.mul_pos (pow_pos hl.pos _) first_period_eq
    nlinarith [hl.two_le]
  have hnot : ¬ ∀ a, satisfies_polynomial_system_1 ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a) := fun h =>
    absurd (stable_subspace_of_commuting_span ⟨Nat.mul_pos (pow_pos hl.pos _) first_period_eq, j, h⟩) (not_le.2 hlt)
  obtain ⟨a, ha⟩ := not_forall.1 hnot
  obtain ⟨b, hb⟩ := not_forall.1 ha
  refine ⟨M * Q ^ j, a, b, fun h => ?_, ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · exact h_le_912 h
    · exact h_le_4437 (hl.dvd_of_dvd_pow h)
  · have h0 := hj a b
    have e : (((N * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1 + 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Nat.sub_add_cancel hA, Matrix.smul_apply, smul_eq_mul, ← hNM]; push_cast; ring
    rw [← e]; exact h0
  · intro h0
    have hb' : ¬ IsIntegral ℤ ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b) := hb
    apply hb'
    have e : (((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]; exact h0

theorem minpoly_degree_le_finrank_sup_bound {L L' : Equ_100} (hL : FiniteDimensional ℚ L) (hL' : FiniteDimensional ℚ L') {c : ℕ}
    (hc : Module.finrank ℚ ↥(L ⊔ L') ≤ c) {z : ℂ} (hz : z ∈ L) : (minpoly ℚ z).natDegree ≤ c := by
  have hz' : z ∈ L ⊔ L' := (le_sup_left : L ≤ L ⊔ L') hz
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz'⟩ : ↥(L ⊔ L'))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(L ⊔ L') := minpoly.natDegree_le _
    _ ≤ c := hc

theorem prod_prime_factors_pow_eq_self {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem prod_factorization_dvd_1 {q : ℕ} (hq : q ≠ 0) (S : Finset ℕ) : ∏ p ∈ S, p ^ q.factorization p ∣ q := by
  classical
  calc ∏ p ∈ S, p ^ q.factorization p ∣ ∏ p ∈ S ∪ q.primeFactors, p ^ q.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        refine (Finset.prod_subset Finset.subset_union_right fun x _ hx => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hx
        simp [hx]
    _ = q := prod_prime_factors_pow_eq_self hq

theorem factorization_bound_on_finset {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset ℕ) (a : ℕ → ℕ) (hS : S ⊆ N.primeFactors)
    (h1 : ∀ p ∈ N.primeFactors, p ∉ S → N.factorization p ≤ u * q.factorization p)
    (h2 : ∀ p ∈ S, N.factorization p ≤ u * q.factorization p + w * a p) :
    N ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
  classical
  calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (prod_prime_factors_pow_eq_self hN).symm
    _ ≤ ∏ p ∈ N.primeFactors, ((p ^ q.factorization p) ^ u * (if p ∈ S then (p ^ a p) ^ w else 1)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have l1 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        split_ifs with hpS
        · rw [← pow_mul, ← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right l1 (by have := h2 p hpS; linarith [mul_comm (q.factorization p) u, mul_comm (a p) w])
        · rw [mul_one, ← pow_mul]
          exact Nat.pow_le_pow_right l1 (by have := h1 p hp hpS; linarith [mul_comm (q.factorization p) u])
    _ = (∏ p ∈ N.primeFactors, p ^ q.factorization p) ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_mem, Finset.inter_eq_right.2 hS, Finset.prod_pow]
    _ ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        gcongr
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (prod_factorization_dvd_1 hq _)

theorem bound_of_prime_factorization_bounds {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset IntegralFieldRealization) (a : IntegralFieldRealization → ℕ)
    (hS : ∀ l ∈ S, l.1 ∣ N) (h1 : ∀ l : IntegralFieldRealization, l.1 ∣ N → l ∉ S → N.factorization l ≤ u * q.factorization l)
    (h2 : ∀ l ∈ S, N.factorization l ≤ u * q.factorization l + w * a l) :
    N ≤ q ^ u * (∏ l ∈ S, l.1 ^ a l) ^ w := by
  classical
  let e : IntegralFieldRealization ↪ ℕ := ⟨fun l => l.1, Subtype.val_injective⟩
  let a' : ℕ → ℕ := fun p => if h : p.Prime then a ⟨p, h⟩ else 0
  have ha' : ∀ l : IntegralFieldRealization, a' l.1 = a l := fun l => by dsimp only [a']; rw [dif_pos l.2]; rfl
  have height_bound_prod : ∏ l ∈ S, l.1 ^ a l = ∏ p ∈ S.map e, p ^ a' p := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun l _ => by rw [← ha' l]; rfl
  rw [height_bound_prod]
  refine factorization_bound_on_finset hN hq (S.map e) a' (fun p hp => ?_) (fun p hp hpS => ?_) (fun p hp => ?_)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    exact Nat.mem_primeFactors.2 ⟨l.2, hS l hl, hN⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    refine h1 ⟨p, hpr⟩ (Nat.dvd_of_mem_primeFactors hp) fun hl => hpS ?_
    exact Finset.mem_map.2 ⟨⟨p, hpr⟩, hl, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    have := h2 l hl
    rw [show e l = l.1 from rfl, ha' l]
    exact this

theorem exists_fiber_prod_pow_ge_prod {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (w : α → ℕ) (hS : S.Nonempty) :
    ∃ t ∈ S.image g, ∏ x ∈ S, w x ≤ (∏ x ∈ S with g x = t, w x) ^ (S.image g).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx)]
  obtain ⟨t, ht, hmax⟩ := (S.image g).exists_max_image (fun t => ∏ x ∈ S with g x = t, w x) (hS.image g)
  exact ⟨t, ht, Finset.prod_le_pow_card _ _ _ hmax⟩


theorem integral_of_differential_integrality (field_valuation_valid : field_valuation_hypothesis) (h_arg_11609 : kernel_generator_valuation_condition_1) (hF : differential_integrality_1) : sized_field_extension_condition := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := field_valuation_valid D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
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
