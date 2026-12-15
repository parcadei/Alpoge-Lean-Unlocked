import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace number_field_extension_property_holds

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_of_regular_at_laurent_place_1 (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : regular_at_laurent_place j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def exists_common_exceptional_integer (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | regular_at_laurent_place j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem mem_regular_algebra_iff {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ exists_common_exceptional_integer j ↔ regular_at_laurent_place j f := Iff.rfl

theorem not_mem_constants_of_order_neg {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem exists_regular_polynomial_multiple [CharZero k] (e : ArithmeticProductHypotheses) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : rational_bivariate_degree_condition k K g) {φ c : K} (hφ : (j φ).order < 0) (h_arg_11675 : regular_at_laurent_place j φ) (hc : c ≠ 0)
    (co_mul_vec_eq_map_of_real_mul_vec : regular_at_laurent_place j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, regular_at_laurent_place j q ∧ aeval φ P = c * q := by
  obtain ⟨trace_bound_of_entry_bounds, hfd, -⟩ := hK.2 φ (not_mem_constants_of_order_neg hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ trace_bound_of_entry_bounds hfd
  obtain ⟨r, hr, hr0, m, hm, h_loc_16964⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← h_loc_16964, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ exists_common_exceptional_integer j := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_arg_11675)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (mem_regular_algebra_iff).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ co_mul_vec_eq_map_of_real_mul_vec _


theorem map_mem_regular_algebra (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : regular_at_laurent_place j f) : j f ∈ regular_away_from_pole_algebra j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def exists_dual_tangent_expansion (j : K →ₐ[k] k⸨X⸩) : exists_common_exceptional_integer j →ₐ[k] regular_away_from_pole_algebra j :=
  (j.comp (exists_common_exceptional_integer j).val).codRestrict (regular_away_from_pole_algebra j) fun f => map_mem_regular_algebra j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : regular_away_from_pole_algebra j →+* ℂ) : exists_common_exceptional_integer j →+* ℂ :=
  χ.comp (exists_dual_tangent_expansion j).toRingHom

theorem pull_character_apply (j : K →ₐ[k] k⸨X⸩) (χ : regular_away_from_pole_algebra j →+* ℂ) {f : K} (hf : f ∈ exists_common_exceptional_integer j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, map_mem_regular_algebra j hf⟩ := rfl

theorem pull_comp_algebra_map (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : regular_away_from_pole_algebra j →+* ℂ)
    (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) :
    (pull j χ).comp (algebraMap k (exists_common_exceptional_integer j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem valuation_aeval_le_one_and_ev {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem polynomial_evaluation_at_exceptional_prime {j : K →ₐ[k] k⸨X⸩} (ε : exists_common_exceptional_integer j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (exists_common_exceptional_integer j)) = σ) {φ c q : K} (h_arg_11675 : φ ∈ exists_common_exceptional_integer j) (co_mul_vec_eq_map_of_real_mul_vec : c ∈ exists_common_exceptional_integer j)
    (h_loc_22326 : q ∈ exists_common_exceptional_integer j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, co_mul_vec_eq_map_of_real_mul_vec⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, h_arg_11675⟩) = 0 := by
  have e : aeval (⟨φ, h_arg_11675⟩ : exists_common_exceptional_integer j) P = ⟨c, co_mul_vec_eq_map_of_real_mul_vec⟩ * ⟨q, h_loc_22326⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (exists_common_exceptional_integer j) ⟨φ, h_arg_11675⟩
  rw [← valuation_aeval_le_one_and_ev ε hε, e, map_mul, h, zero_mul]

theorem laurent_derivative_single_one :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem derivation_frame_identity (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 frame_residual f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : frame_residual ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * frame_residual) :
    D f * (2 * frame_residual * aeval x0 s ^ 2) = 2 * frame_residual * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * frame_residual) * aeval x0 s - (aeval x0 p + aeval x0 q * frame_residual) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * frame_residual * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * frame_residual * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem monomial_sum_expansion (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem bounded_degree_representation (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [monomial_sum_expansion r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem eval_scaled_polynomial_3 (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, bounded_degree_representation hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, bounded_degree_representation hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [monomial_sum_expansion r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem specialized_denominator_ne_zero (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_mem_2362 : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, h_mem_2362⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have h_loc_6042 : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_10654 : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, bounded_degree_representation hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, bounded_degree_representation hc hcx p h_loc_6042⟩ +
        ⟨_, bounded_degree_representation hc hcx q h_loc_10654⟩ * ⟨_, h_mem_2362⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [eval_scaled_polynomial_3 ε hc hcx hε s hsN h0, eval_scaled_polynomial_3 ε hc hcx hε p h_loc_6042 h0,
    eval_scaled_polynomial_3 ε hc hcx hε q h_loc_10654 h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, h_mem_2362⟩ = ε ⟨c, hc⟩ * (ε ⟨_, h_mem_2362⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem specialized_ratio_sq (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_mem_2362 : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, h_mem_2362⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, bounded_degree_representation hc hcx G le_rfl⟩ : B) =
      ⟨_, h_mem_2362⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [eval_scaled_polynomial_3 ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section h_arg_167

def valuation_of_directional_difference (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def exists_annihilator_mod_principal (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem is_open_annihilator (n : ℤ) : IsOpen (exists_annihilator_mod_principal n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def exists_common_coordinate_indexing (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem chart_derivative_formula {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ exists_annihilator_mod_principal (4 * k + (i : ℕ))) : exists_common_coordinate_indexing u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [exists_common_coordinate_indexing, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem mem_translated_quarter_iff {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ exists_annihilator_mod_principal (4 * k + (i : ℕ)) ↔ u - valuation_of_directional_difference i k ∈ exists_annihilator_mod_principal k := by
  simp only [exists_annihilator_mod_principal, valuation_of_directional_difference, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def local_sq_error_cutoff_estimate (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  exists_annihilator_mod_principal (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - valuation_of_directional_difference p.1 p.2) ⁻¹' U p.1

def exists_uniform_weight_relation (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, local_sq_error_cutoff_estimate U p

def exists_simultaneous_valuation_witness {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (exists_common_coordinate_indexing u).1 (u - valuation_of_directional_difference (exists_common_coordinate_indexing u).1 (exists_common_coordinate_indexing u).2)

theorem is_open_combined_domain {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (exists_uniform_weight_relation U) :=
  isOpen_iUnion fun p => (is_open_annihilator _).inter ((hU p.1).preimage (by fun_prop))

theorem simultaneous_witness_eq_sum {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ exists_annihilator_mod_principal (4 * k + (i : ℕ))) : exists_simultaneous_valuation_witness F u = F i (u - valuation_of_directional_difference i k) := by
  simp only [exists_simultaneous_valuation_witness, chart_derivative_formula hu]

theorem eval_on_translated_quarter {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ exists_annihilator_mod_principal (4 * k + (i : ℕ))) : exists_simultaneous_valuation_witness F =ᶠ[nhds u] fun v => F i (v - valuation_of_directional_difference i k) :=
  Filter.eventually_of_mem ((is_open_annihilator _).mem_nhds hu) fun _ wed_100 => simultaneous_witness_eq_sum F wed_100

theorem mem_periodic_union_iff {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ exists_uniform_weight_relation U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ exists_annihilator_mod_principal (4 * k + (i : ℕ)) ∧ u - valuation_of_directional_difference i k ∈ U i := by
  simp only [exists_uniform_weight_relation, local_sq_error_cutoff_estimate, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem coordinate_derivative_congruence (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ exists_annihilator_mod_principal (4 * k + (i : ℕ))) : deriv (exists_simultaneous_valuation_witness Φ) u = deriv (Φ i) (u - valuation_of_directional_difference i k) := by
  rw [(eval_on_translated_quarter Φ hu).deriv_eq, deriv_comp_sub_const]

theorem differentiable_on_combined_map {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (exists_simultaneous_valuation_witness Φ) (exists_uniform_weight_relation U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := mem_periodic_union_iff.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - valuation_of_directional_difference i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (eval_on_translated_quarter Φ hs)).differentiableWithinAt

theorem measurable_combined_map {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (exists_simultaneous_valuation_witness h) := by
  have : exists_simultaneous_valuation_witness h = (fun q : ℂ × ℤ =>
      h (exists_common_coordinate_indexing (q.2 : ℂ)).1 (q.1 - valuation_of_directional_difference (exists_common_coordinate_indexing (q.2 : ℂ)).1 (exists_common_coordinate_indexing (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [exists_simultaneous_valuation_witness, exists_common_coordinate_indexing]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (exists_common_coordinate_indexing (n : ℂ)).1).comp (measurable_id.sub_const (valuation_of_directional_difference (exists_common_coordinate_indexing (n : ℂ)).1 (exists_common_coordinate_indexing (n : ℂ)).2))

end h_arg_167

section quadruple_pair_condition

theorem pairwise_disjoint_branches : Pairwise (Function.onFun Disjoint exists_annihilator_mod_principal) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem compare_dominated_families (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    local_sq_error_cutoff_estimate U (i, k) = (fun u => u - valuation_of_directional_difference i k) ⁻¹' (exists_annihilator_mod_principal k ∩ U i) := by
  ext u
  simp only [local_sq_error_cutoff_estimate, Set.mem_inter_iff, Set.mem_preimage, mem_translated_quarter_iff]

theorem weighted_derivative_integral_le {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in exists_uniform_weight_relation U, exists_simultaneous_valuation_witness h u * ‖deriv (exists_simultaneous_valuation_witness Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in local_sq_error_cutoff_estimate U p, exists_simultaneous_valuation_witness h u * ‖deriv (exists_simultaneous_valuation_witness Φ) u‖ₑ ^ 2 =
      ∫⁻ z in exists_annihilator_mod_principal p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (exists_annihilator_mod_principal k ∩ U i) := ((is_open_annihilator k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in exists_annihilator_mod_principal k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (valuation_of_directional_difference i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← compare_dominated_families]
    refine setLIntegral_congr_fun ((compare_dominated_families U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [simultaneous_witness_eq_sum h hu.1, coordinate_derivative_congruence Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((is_open_annihilator k).inter (hU i)).measurableSet)
    (fun m n hmn => (pairwise_disjoint_branches hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def exists_finite_coordinates_of_rel_prime : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem exceptional_set_volume_zero : volume exists_finite_coordinates_of_rel_prime = 0 := by
  have hl : exists_finite_coordinates_of_rel_prime = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [exists_finite_coordinates_of_rel_prime]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem analytic_image_volume_zero {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ exists_finite_coordinates_of_rel_prime)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right exceptional_set_volume_zero)

theorem fiber_weight_sum {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ exists_finite_coordinates_of_rel_prime)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ exists_uniform_weight_relation U | exists_simultaneous_valuation_witness Φ u = T ∧ deriv (exists_simultaneous_valuation_witness Φ) u ≠ 0}, exists_simultaneous_valuation_witness h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz h_loc_16434 ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, h_loc_16434⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + valuation_of_directional_difference i ⌊z.re⌋ ∈ exists_annihilator_mod_principal (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz h_loc_16434
    rw [mem_translated_quarter_iff, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz h_loc_16434 ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ exists_uniform_weight_relation U | exists_simultaneous_valuation_witness Φ u = T ∧ deriv (exists_simultaneous_valuation_witness Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + valuation_of_directional_difference x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, h_loc_16434, hd⟩ := x
      have hm := hs i z hz h_loc_16434
      refine ⟨mem_periodic_union_iff.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [simultaneous_witness_eq_sum Φ hm, add_sub_cancel_right, h_loc_16434]
      · rw [coordinate_derivative_congruence Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, h_loc_16434, hd⟩ ⟨i', z', hz', hle_100, hd'⟩ hee
    have hu : z + valuation_of_directional_difference i ⌊z.re⌋ = z' + valuation_of_directional_difference i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := chart_derivative_formula (hs i z hz h_loc_16434)
    have h2 := chart_derivative_formula (hs i' z' hz' hle_100)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), exists_simultaneous_valuation_witness h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, h_loc_16434, hd⟩ := z
        simp only [e]
        rw [simultaneous_witness_eq_sum h (hs i z hz h_loc_16434), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => exists_simultaneous_valuation_witness h u.1)

theorem fiber_sum_integral_formula (h_arg_4240 : rank_one_valuation_condition) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ exists_finite_coordinates_of_rel_prime)) = 0 :=
    measure_iUnion_null fun i => analytic_image_volume_zero (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ exists_uniform_weight_relation U | exists_simultaneous_valuation_witness Φ u = T ∧ deriv (exists_simultaneous_valuation_witness Φ) u ≠ 0}, exists_simultaneous_valuation_witness h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact fiber_weight_sum Φ h hT
    _ ≤ ∫⁻ u in exists_uniform_weight_relation U, exists_simultaneous_valuation_witness h u * ‖deriv (exists_simultaneous_valuation_witness Φ) u‖ₑ ^ 2 :=
        h_arg_4240 _ _ _ (is_open_combined_domain hU) (differentiable_on_combined_map hU hΦ) (measurable_combined_map hh)
    _ ≤ _ := weighted_derivative_integral_le hU Φ hh

end quadruple_pair_condition

section differential_extension_condition_6

def distinguished_complex_coordinate (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def complex_quadruple (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem quarter_factor_sq_mul_eq_one (i : Fin 4) : complex_quadruple i ^ 2 * distinguished_complex_coordinate i = 1 := by
  fin_cases i <;> simp [complex_quadruple, distinguished_complex_coordinate]

def exists_integral_commutator_expansion (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := complex_quadruple i * (distinguished_complex_coordinate i * Gc.eval z) ^ (2⁻¹ : ℂ)

def prime_quotient_substitution_relations (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | distinguished_complex_coordinate i * Gc.eval z ∈ Complex.slitPlane}

theorem is_open_substitution_locus (Gc : ℂ[X]) (i : Fin 4) : IsOpen (prime_quotient_substitution_relations Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem square_root_branch_sq (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : exists_integral_commutator_expansion Gc i z ^ 2 = Gc.eval z := by
  rw [exists_integral_commutator_expansion, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, quarter_factor_sq_mul_eq_one, one_mul]

theorem commutator_expansion_ne_zero {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ prime_quotient_substitution_relations Gc i) : exists_integral_commutator_expansion Gc i z ≠ 0 := by
  intro h
  have h2 := square_root_branch_sq Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : distinguished_complex_coordinate i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem has_deriv_at_sqrt_branch {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ prime_quotient_substitution_relations Gc i) :
    HasDerivAt (exists_integral_commutator_expansion Gc i) ((derivative Gc).eval z / (2 * exists_integral_commutator_expansion Gc i z)) z := by
  have hd : HasDerivAt (fun z => distinguished_complex_coordinate i * Gc.eval z) (distinguished_complex_coordinate i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (complex_quadruple i)
  refine h.congr_deriv ?_
  have hb := commutator_expansion_ne_zero hz
  have hs : (distinguished_complex_coordinate i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [exists_integral_commutator_expansion, h0, mul_zero]
  have e1 : (distinguished_complex_coordinate i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((distinguished_complex_coordinate i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, exists_integral_commutator_expansion]
  have hk := quarter_factor_sq_mul_eq_one i
  have hbf : complex_quadruple i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (distinguished_complex_coordinate i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc complex_quadruple i * (2⁻¹ * r⁻¹ * (distinguished_complex_coordinate i * (derivative Gc).eval z))
      = (complex_quadruple i ^ 2 * distinguished_complex_coordinate i) * (derivative Gc).eval z / (2 * (complex_quadruple i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem exists_matching_sqrt_branch {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ prime_quotient_substitution_relations Gc i ∧ exists_integral_commutator_expansion Gc i z = w := by
  have key : ∀ i, z ∈ prime_quotient_substitution_relations Gc i → exists_integral_commutator_expansion Gc i z = w ∨ exists_integral_commutator_expansion Gc i z = -w := by
    intro i _
    have h := square_root_branch_sq Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, complex_quadruple (i + 1 + 1 - 1 - 1) = complex_quadruple i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have h_loc_23187 : z ∈ prime_quotient_substitution_relations Gc 0 := by simpa [prime_quotient_substitution_relations, distinguished_complex_coordinate] using hs
    have h_loc_21736 : z ∈ prime_quotient_substitution_relations Gc 1 := by simpa [prime_quotient_substitution_relations, distinguished_complex_coordinate] using hs
    rcases key 0 h_loc_23187 with h | h
    · exact ⟨0, h_loc_23187, h⟩
    · refine ⟨1, h_loc_21736, ?_⟩
      have : exists_integral_commutator_expansion Gc 1 z = -exists_integral_commutator_expansion Gc 0 z := by simp [exists_integral_commutator_expansion, complex_quadruple, distinguished_complex_coordinate]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun twisted_real_part_cosine_bound => hG (Complex.ext twisted_real_part_cosine_bound hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ prime_quotient_substitution_relations Gc 2 := by simpa [prime_quotient_substitution_relations, distinguished_complex_coordinate] using hs'
    have h_loc_24669 : z ∈ prime_quotient_substitution_relations Gc 3 := by simpa [prime_quotient_substitution_relations, distinguished_complex_coordinate] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, h_loc_24669, ?_⟩
      have : exists_integral_commutator_expansion Gc 3 z = -exists_integral_commutator_expansion Gc 2 z := by simp [exists_integral_commutator_expansion, complex_quadruple, distinguished_complex_coordinate]
      rw [this, h, neg_neg]

end differential_extension_condition_6

section DifferentialExactness

def val_173 {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def exists_uniform_matrix_bounds {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem map_polynomial_transform {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (val_173 G Q S).map f = val_173 (G.map f) (Q.map f) (S.map f) := by
  simp [val_173, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem map_polynomial_pair_1 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (exists_uniform_matrix_bounds P S).map f = exists_uniform_matrix_bounds (P.map f) (S.map f) := by
  simp [exists_uniform_matrix_bounds, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem eval_of_nested_relation [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => eq_zero_of_rat_mul_integral (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact eq_zero_of_rat_mul_integral h

theorem quarter_transform_identity {Gc projections_preserve_neg_eigenspace integral_transform_congruence Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ prime_quotient_substitution_relations Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (projections_preserve_neg_eigenspace.eval z + integral_transform_congruence.eval z * exists_integral_commutator_expansion Gc i z) / Sc.eval z)
      (((val_173 Gc integral_transform_congruence Sc).eval z + (exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval z * exists_integral_commutator_expansion Gc i z) /
        (2 * exists_integral_commutator_expansion Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((projections_preserve_neg_eigenspace.hasDerivAt z).add ((integral_transform_congruence.hasDerivAt z).mul (has_deriv_at_sqrt_branch hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := commutator_expansion_ne_zero hz
  have hsq := square_root_branch_sq Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, val_173, exists_uniform_matrix_bounds, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative integral_transform_congruence).eval z * Sc.eval z - 2 * integral_transform_congruence.eval z * (derivative Sc).eval z) * hsq

theorem derivation_frame_polynomial_identity (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 frame_residual f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : frame_residual ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * frame_residual) :
    D f * (2 * frame_residual * aeval x0 s ^ 2) = aeval x0 (val_173 G q s) + aeval x0 (exists_uniform_matrix_bounds p s) * frame_residual := by
  rw [derivation_frame_identity D hx hy hf]
  simp only [val_173, exists_uniform_matrix_bounds, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem tag_map_of_disjoint_indices {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (hlo_136 : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := hlo_136 f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, valuation_aeval_le_one_and_ev ε₁ h₁, valuation_aeval_le_one_and_ev ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem linear_combination_of_unit_det [CharZero k] (e : ArithmeticProductHypotheses) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : rational_bivariate_degree_condition k K g)
    (h_loc_11985 : ∀ f : K, ∃ c ≠ 0, regular_at_laurent_place j c ∧ regular_at_laurent_place j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ regular_at_laurent_place j D ∧
      (∀ l, regular_at_laurent_place j (E l)) ∧ ∀ f, regular_at_laurent_place j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨trace_bound_of_entry_bounds, hfd, -⟩ := hK.2 φ (not_mem_constants_of_order_neg hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ trace_bound_of_entry_bounds hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d has_matrix_derivative_at_ratio h_le_1971 con_105 using fun l : s => h_loc_11985 (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => has_matrix_derivative_at_ratio l, ?_, ?_, ?_⟩
  · exact (mem_regular_algebra_iff).1 (Subalgebra.prod_mem _ fun l _ => h_le_1971 l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show regular_at_laurent_place j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (mem_regular_algebra_iff).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => h_le_1971 l') (con_105 l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := integral_of_regular_at_laurent_place_1 j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem finite_coordinate_cover [CharZero k] (e : ArithmeticProductHypotheses) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : rational_bivariate_degree_condition k K g)
    {φ : K} (hφ : (j φ).order < 0) (h_arg_11675 : regular_at_laurent_place j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : regular_at_laurent_place j u) :
    {T : ℂ | ∃ χ : regular_away_from_pole_algebra j →+* ℂ, χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧
      χ ⟨j φ, map_mem_regular_algebra j h_arg_11675⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, h_loc_22326, hP⟩ := exists_regular_polynomial_multiple e j hK hφ h_arg_11675 hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact polynomial_evaluation_at_exceptional_prime (pull j χ) (pull_comp_algebra_map j χ hχ) h_arg_11675 huo h_loc_22326 hP h0

theorem enorm_div_sqrt_mul_le {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem supremum_eq_max_value {h_arg_8156 h_arg_333 h_arg_3626 dependent_pair_germ_bound PolynomialExpressionBound exists_symplectic_action_with_shift N2 w : ℂ} (module_condition_of_valuation_and_aut : h_arg_3626 ≠ 0) (hS : PolynomialExpressionBound ≠ 0) (hw : w ≠ 0)
    (hd : h_arg_8156 + h_arg_333 * w ≠ 0) (hp : exists_symplectic_action_with_shift + N2 * w ≠ 0) (hm : exists_symplectic_action_with_shift - N2 * w ≠ 0) :
    (h_arg_8156 * (2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * exists_symplectic_action_with_shift) + h_arg_333 * -(2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * N2) * w ^ 2 +
      (h_arg_8156 * -(2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * N2) + h_arg_333 * (2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * exists_symplectic_action_with_shift)) * w) /
        (h_arg_3626 * (exists_symplectic_action_with_shift ^ 2 - N2 ^ 2 * w ^ 2)) / ((h_arg_8156 + h_arg_333 * w) / h_arg_3626) =
      dependent_pair_germ_bound / (w * ((exists_symplectic_action_with_shift + N2 * w) / (2 * w * PolynomialExpressionBound ^ 2))) := by
  have e : h_arg_8156 * (2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * exists_symplectic_action_with_shift) + h_arg_333 * -(2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * N2) * w ^ 2 +
      (h_arg_8156 * -(2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * N2) + h_arg_333 * (2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * exists_symplectic_action_with_shift)) * w =
      2 * dependent_pair_germ_bound * PolynomialExpressionBound ^ 2 * (h_arg_8156 + h_arg_333 * w) * (exists_symplectic_action_with_shift - N2 * w) := by ring
  have e2 : exists_symplectic_action_with_shift ^ 2 - N2 ^ 2 * w ^ 2 = (exists_symplectic_action_with_shift + N2 * w) * (exists_symplectic_action_with_shift - N2 * w) := by ring
  have hm' : exists_symplectic_action_with_shift - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : exists_symplectic_action_with_shift + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end DifferentialExactness

end number_field_extension_property_holds

theorem number_field_extension_property_holds : foundational_condition := by
  intro e generalized_eigenvector_mul exists_spanning_field_generators h_arg_4240 k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ h_loc_18941
  classical
  obtain ⟨h2, hsep, exists_weighted_homogeneous_monic_relation, -⟩ := hG
  have h_lt_1250 : 0 < G.natDegree := by omega
  have differential_eq : 2 ≤ G.natDegree := by omega
  have hne_106 : G ≠ 0 := fun h => by simp [h] at exists_weighted_homogeneous_monic_relation
  obtain ⟨h_loc_16151, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => h_loc_16151 ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G hne_106; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨base_change_morphism, h_arg_11675, hφ⟩ := e.dedekind_condition_6 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, h_loc_11985⟩ := e.card_mul_error_le k K g j hgen ⟨_, ht⟩
  obtain ⟨mat_106, -⟩ := e.absolute_value_extension_laws k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := exists_spanning_field_generators k K G x y h2 hsep h_lt_1250 hH
  obtain ⟨c1, h_le_4032, h_arg_12308, h_arg_13654⟩ := h_loc_11985 x
  obtain ⟨c2, h_loc_14917, h_arg_5694, h_arg_3853⟩ := h_loc_11985 y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero h_le_4032 h_loc_14917
  have co_mul_vec_eq_map_of_real_mul_vec : c1 * c2 ∈ number_field_extension_property_holds.exists_common_exceptional_integer j := Subalgebra.mul_mem _ h_arg_12308 h_arg_5694
  have hcx : c1 * c2 * x ∈ number_field_extension_property_holds.exists_common_exceptional_integer j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ h_arg_13654 h_arg_5694
  have h_mem_2362 : c1 * c2 * y ∈ number_field_extension_property_holds.exists_common_exceptional_integer j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ h_arg_12308 h_arg_3853
  obtain ⟨⟨P, Q, S, hS0, h_loc_7355⟩, -⟩ := hrep base_change_morphism
  obtain ⟨D, hD⟩ := generalized_eigenvector_mul k
  have hne_103 : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, number_field_extension_property_holds.laurent_derivative_single_one]
  have h_loc_23498 : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have h_ne_zero_746 : j base_change_morphism * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j h_loc_7355
  have h_loc_5542 := number_field_extension_property_holds.derivation_frame_polynomial_identity D hne_103 h_loc_23498 h_ne_zero_746
  set n1 := number_field_extension_property_holds.val_173 G Q S with hn1
  set power_growth_estimate_of_le_pow := number_field_extension_property_holds.exists_uniform_matrix_bounds P S with hn2
  set ν := aeval x n1 + aeval x power_growth_estimate_of_le_pow * y with hν
  have h_le_3842 : j ν = aeval (j x) n1 + aeval (j x) power_growth_estimate_of_le_pow * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have h_mem_2158 : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have h_loc_10244 : j y ≠ 0 := (map_ne_zero j).2 hy0
  have h_ne_zero_754 : D (j base_change_morphism) ≠ 0 := by rw [hD]; exact number_field_extension_property_holds.eval_of_nested_relation hφ
  have h_loc_5653 : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [h_le_3842, ← h_loc_5542] at h'
    have hlo_146 : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero h_ne_zero_754 (mul_ne_zero (mul_ne_zero hlo_146 h_loc_10244) (pow_ne_zero 2 h_mem_2158)) h'
  have hν' : aeval x n1 - aeval x power_growth_estimate_of_le_pow * y ≠ 0 := by
    intro h
    have h' := hind n1 (-power_growth_estimate_of_le_pow) (by rw [map_neg]; linear_combination h)
    apply h_loc_5653; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - power_growth_estimate_of_le_pow ^ 2 * G with h_arg_5314
  have hm : aeval x m = ν * (aeval x n1 - aeval x power_growth_estimate_of_le_pow * y) := by
    simp only [h_arg_5314, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x power_growth_estimate_of_le_pow) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero h_loc_5653 hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with h_arg_5757
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * power_growth_estimate_of_le_pow)) * y := by
    rw [hm, h_arg_5757]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, has_matrix_derivative_at_ratio, h_le_1971, h_arg_9873⟩ := h_loc_11985 f
  obtain ⟨⟨pd, period_lattice_transform, sd, h_loc_11828, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * power_growth_estimate_of_le_pow) with hB
  have h_loc_14789 : d * f * aeval x (sd * m) = aeval x (pd * A + period_lattice_transform * B * G) +
      aeval x (pd * B + period_lattice_transform * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x period_lattice_transform * aeval x B) * hy
  have hφA : j base_change_morphism ∈ regular_away_from_pole_algebra j := number_field_extension_property_holds.map_mem_regular_algebra j h_arg_11675
  have h_le_1245 : j d ∈ regular_away_from_pole_algebra j := number_field_extension_property_holds.map_mem_regular_algebra j h_le_1971
  have h_mem_754 : j (d * f) ∈ regular_away_from_pole_algebra j := number_field_extension_property_holds.map_mem_regular_algebra j h_arg_9873
  refine ⟨⟨j base_change_morphism, hφA⟩, ⟨j (d * f), h_mem_754⟩, ⟨j d, h_le_1245⟩, ?_, ?_, ?_⟩
  · intro h; exact has_matrix_derivative_at_ratio ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j base_change_morphism) ^ 1
    rw [pow_one, ← hD]
    have eva_108 : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have hlo_146 : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero hlo_146 h_loc_10244) (pow_ne_zero 2 h_mem_2158)
    have h_loc_18136 : D (j base_change_morphism) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff eva_108,
        h_le_3842]
      exact h_loc_5542
    rw [h_loc_18136, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [h_arg_5757]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, DomainScaleBound, E, h_arg_715, h_arg_8768, h_loc_22671, hlo_136⟩ := number_field_extension_property_holds.linear_combination_of_unit_det e j hgen h_loc_11985 hφ
    obtain ⟨⟨map_polynomial_coefficients_2, h_loc_24982, h_loc_14320, h_arg_6601, h_loc_9630⟩, -⟩ := hrep DomainScaleBound
    choose pE h_loc_19501 affine_product_remainder_le h_arg_8099 h_loc_23715 using fun l => (hrep (E l)).1
    set c := c1 * c2 with h_arg_12545
    set Gc := G.map σ with hco_100
    set projections_preserve_neg_eigenspace := P.map σ with hPc
    set integral_transform_congruence := Q.map σ with one_sub_commutes_ad
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => number_field_extension_property_holds.prime_quotient_substitution_relations Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (projections_preserve_neg_eigenspace.eval z + integral_transform_congruence.eval z * number_field_extension_property_holds.exists_integral_commutator_expansion Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (number_field_extension_property_holds.exists_integral_commutator_expansion Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (number_field_extension_property_holds.is_open_substitution_locus Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have h_cont_57 : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (number_field_extension_property_holds.quarter_transform_identity hz.1 hz.2).differentiableAt.differentiableWithinAt
    have h_monic_45 : ∀ i, Measurable (hh i) := fun i => by
      have h_loc_19016 : Measurable (number_field_extension_property_holds.exists_integral_commutator_expansion Gc i) := by
        unfold number_field_extension_property_holds.exists_integral_commutator_expansion
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (h_loc_19016.mul (measurable_deriv _))).enorm.pow_const 2
    have h_loc_13805 : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ number_field_extension_property_holds.exists_common_exceptional_integer j := fun r =>
      number_field_extension_property_holds.bounded_degree_representation co_mul_vec_eq_map_of_real_mul_vec hcx r le_rfl
    have h_loc_5104 : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (regular_away_from_pole_algebra j →+* ℂ) → Prop := fun χ =>
      number_field_extension_property_holds.pull j χ ⟨c, co_mul_vec_eq_map_of_real_mul_vec⟩ ≠ 0 ∧ number_field_extension_property_holds.pull j χ ⟨c * y, h_mem_2362⟩ ≠ 0 ∧
      number_field_extension_property_holds.pull j χ ⟨_, h_loc_13805 S⟩ ≠ 0 ∧ number_field_extension_property_holds.pull j χ ⟨_, h_loc_13805 m⟩ ≠ 0 ∧
      number_field_extension_property_holds.pull j χ ⟨d, h_le_1971⟩ ≠ 0 ∧ number_field_extension_property_holds.pull j χ ⟨_, h_loc_13805 sd⟩ ≠ 0 ∧
      number_field_extension_property_holds.pull j χ ⟨DomainScaleBound, h_arg_8768⟩ ≠ 0 ∧ number_field_extension_property_holds.pull j χ ⟨_, h_loc_13805 h_loc_14320⟩ ≠ 0 ∧
      ∀ l, number_field_extension_property_holds.pull j χ ⟨_, h_loc_13805 (affine_product_remainder_le l)⟩ ≠ 0
    let reduction_of_canonical_height_hypotheses : Set ℂ := {T | ∃ χ : regular_away_from_pole_algebra j →+* ℂ, χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧
      χ ⟨j base_change_morphism, hφA⟩ = T ∧ ¬ good χ}
    have h_loc_9509 : reduction_of_canonical_height_hypotheses.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : regular_at_laurent_place j u) =>
        number_field_extension_property_holds.finite_coordinate_cover e j hgen hφ h_arg_11675 σ hu0 huo
      refine (((((((((Z _ hc0 co_mul_vec_eq_map_of_real_mul_vec).union (Z _ (mul_ne_zero hc0 hy0) h_mem_2362)).union
        (Z _ (h_loc_5104 S hS0) (h_loc_13805 S))).union (Z _ (h_loc_5104 m hmp) (h_loc_13805 m))).union
        (Z _ has_matrix_derivative_at_ratio h_le_1971)).union (Z _ (h_loc_5104 sd h_loc_11828) (h_loc_13805 sd))).union (Z _ h_arg_715 h_arg_8768)).union
        (Z _ (h_loc_5104 h_loc_14320 h_arg_6601) (h_loc_13805 h_loc_14320))).union
        (Set.countable_iUnion fun l => Z _ (h_loc_5104 (affine_product_remainder_le l) (h_arg_8099 l)) (h_loc_13805 (affine_product_remainder_le l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have hlo_133 : ∀ T, T ∉ reduction_of_canonical_height_hypotheses → (∑' χ : {χ : regular_away_from_pole_algebra j →+* ℂ //
        χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧ χ ⟨j base_change_morphism, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), h_mem_754⟩ / χ.1 ⟨j d, h_le_1245⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have hlo_168 : ∀ χ : regular_away_from_pole_algebra j →+* ℂ, χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ →
          χ ⟨j base_change_morphism, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (regular_away_from_pole_algebra j →+* ℂ) → ℂ := fun χ =>
        number_field_extension_property_holds.pull j χ ⟨c * x, hcx⟩ / number_field_extension_property_holds.pull j χ ⟨c, co_mul_vec_eq_map_of_real_mul_vec⟩
      let exists_bounded_analytic_order : (regular_away_from_pole_algebra j →+* ℂ) → ℂ := fun χ =>
        number_field_extension_property_holds.pull j χ ⟨c * y, h_mem_2362⟩ / number_field_extension_property_holds.pull j χ ⟨c, co_mul_vec_eq_map_of_real_mul_vec⟩
      have key : ∀ χ : {χ : regular_away_from_pole_algebra j →+* ℂ //
          χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧ χ ⟨j base_change_morphism, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            number_field_extension_property_holds.exists_integral_commutator_expansion Gc i (zc χ.1) = exists_bounded_analytic_order χ.1 ∧
            ‖χ.1 ⟨j (d * f), h_mem_754⟩ / χ.1 ⟨j d, h_le_1245⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := hlo_168 χ h1 h2
        have hε := number_field_extension_property_holds.pull_comp_algebra_map j χ h1
        have exists_norm_reduction := number_field_extension_property_holds.specialized_ratio_sq (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε h_mem_2362 hy differential_eq g1
        have hw0 : exists_bounded_analytic_order χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, h_loc_19016⟩ := number_field_extension_property_holds.exists_matching_sqrt_branch exists_norm_reduction hw0
        have ev := fun r : k[X] =>
          number_field_extension_property_holds.eval_scaled_polynomial_3 (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε r (le_refl r.natDegree) g1
        have h_loc_18029 : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply lift_compatibility_of_intertwining; rw [ev S, h0, mul_zero]
        have h_le_8158 : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply level_subgroup_of_matrix_and_polynomial; rw [ev m, h0, mul_zero]
        have h_ne_zero_1095 : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply determinant_bounds_of_local_subgroups; rw [ev sd, h0, mul_zero]
        have h_loc_21117 := number_field_extension_property_holds.specialized_denominator_ne_zero (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε h_mem_2362 h_arg_11675 h_loc_7355 g1 h_loc_18029
        have h_lt_573 := number_field_extension_property_holds.specialized_denominator_ne_zero (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε h_mem_2362 h_le_1971 hdr g1 h_ne_zero_1095
        have h_loc_19017 := number_field_extension_property_holds.specialized_denominator_ne_zero (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε h_mem_2362 h_arg_9873 h_loc_14789 g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero h_ne_zero_1095 h_le_8158)
        have has_deriv_at_radial_eval := (number_field_extension_property_holds.quarter_transform_identity (projections_preserve_neg_eigenspace := projections_preserve_neg_eigenspace) (integral_transform_congruence := integral_transform_congruence) hzi h_loc_18029).deriv
        have hN : (m.map σ).eval (zc χ) = (number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) ^ 2 -
            (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [h_arg_5314, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            number_field_extension_property_holds.map_polynomial_transform, number_field_extension_property_holds.map_polynomial_pair_1, eval_sub, eval_mul, eval_pow]
          rfl
        have h_loc_6181 : (number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) +
            (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ) * exists_bounded_analytic_order χ ≠ 0 := by
          intro h0; apply h_le_8158; rw [hN, ← exists_norm_reduction]; linear_combination
            ((number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) - (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ) * exists_bounded_analytic_order χ) * h0
        have h_loc_7539 : (number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) -
            (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ) * exists_bounded_analytic_order χ ≠ 0 := by
          intro h0; apply h_le_8158; rw [hN, ← exists_norm_reduction]; linear_combination
            ((number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) + (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ) * exists_bounded_analytic_order χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, h_loc_18029⟩, ?_, ?_, h_loc_19016, ?_⟩
        · show (projections_preserve_neg_eigenspace.eval _ + integral_transform_congruence.eval _ * number_field_extension_property_holds.exists_integral_commutator_expansion Gc i _) / Sc.eval _ = T
          rw [h_loc_19016]
          exact h_loc_21117.symm.trans h2
        · show deriv (fun z => (projections_preserve_neg_eigenspace.eval z + integral_transform_congruence.eval z * number_field_extension_property_holds.exists_integral_commutator_expansion Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [has_deriv_at_radial_eval, h_loc_19016]
          exact div_ne_zero h_loc_6181 (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 h_loc_18029))
        · show ‖χ ⟨j (d * f), h_mem_754⟩ / χ ⟨j d, h_le_1245⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (number_field_extension_property_holds.exists_integral_commutator_expansion Gc i (zc χ) * deriv (fun z => (projections_preserve_neg_eigenspace.eval z + integral_transform_congruence.eval z *
              number_field_extension_property_holds.exists_integral_commutator_expansion Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), h_mem_754⟩ = number_field_extension_property_holds.pull j χ ⟨d * f, h_arg_9873⟩ := rfl
          have hb : χ ⟨j d, h_le_1245⟩ = number_field_extension_property_holds.pull j χ ⟨d, h_le_1971⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (period_lattice_transform.map σ).eval (zc χ) * exists_bounded_analytic_order χ ≠ 0 := by
            intro h0; apply polynomial_bound_of_joint_filtration; rw [h_lt_573, h0, zero_div]
          rw [ha, hb, h_loc_19017, h_lt_573, has_deriv_at_radial_eval, h_loc_19016]
          have h_loc_6067 : exists_bounded_analytic_order χ ^ 2 = (G.map σ).eval (zc χ) := exists_norm_reduction
          have h_loc_2290 : (number_field_extension_property_holds.val_173 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (number_field_extension_property_holds.exists_uniform_matrix_bounds (P.map σ) (S.map σ)).eval (zc χ) * exists_bounded_analytic_order χ ≠ 0 := h_loc_6181
          have h_loc_7576 : (number_field_extension_property_holds.val_173 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (number_field_extension_property_holds.exists_uniform_matrix_bounds (P.map σ) (S.map σ)).eval (zc χ) * exists_bounded_analytic_order χ ≠ 0 := h_loc_7539
          have h_loc_3008 : (S.map σ).eval (zc χ) ≠ 0 := h_loc_18029
          have h_loc_3274 : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, number_field_extension_property_holds.map_polynomial_transform]
            rfl
          have h_loc_9518 : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, number_field_extension_property_holds.map_polynomial_pair_1]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have h_loc_19531 : (number_field_extension_property_holds.val_173 Gc integral_transform_congruence Sc).eval (zc χ) ^ 2 -
              (number_field_extension_property_holds.exists_uniform_matrix_bounds projections_preserve_neg_eigenspace Sc).eval (zc χ) ^ 2 * exists_bounded_analytic_order χ ^ 2 ≠ 0 := by
            rw [exists_norm_reduction]; rwa [hN] at h_le_8158
          rw [h_loc_3274, h_loc_9518, hN, ← h_loc_6067]
          exact number_field_extension_property_holds.supremum_eq_max_value h_ne_zero_1095 h_loc_18029 hw0 hnum h_loc_6181 h_loc_7539
      have complex_function_pairing : ∀ χ : {χ : regular_away_from_pole_algebra j →+* ℂ //
          χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧ χ ⟨j base_change_morphism, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ number_field_extension_property_holds.exists_common_exceptional_integer j) (pu le_pow_of_exponent_le exists_injective_matrix_extension : k[X]),
          u * aeval x exists_injective_matrix_extension = aeval x pu + aeval x le_pow_of_exponent_le * y →
          number_field_extension_property_holds.pull j χ.1 ⟨_, h_loc_13805 exists_injective_matrix_extension⟩ ≠ 0 →
          number_field_extension_property_holds.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (le_pow_of_exponent_le.map σ).eval (zc χ.1) * exists_bounded_analytic_order χ.1) / (exists_injective_matrix_extension.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu le_pow_of_exponent_le exists_injective_matrix_extension hr eva_108
        have hε := number_field_extension_property_holds.pull_comp_algebra_map j χ h1
        have g1 := (hlo_168 χ h1 h2).1
        have log_height_le_of_size_bound : (exists_injective_matrix_extension.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply eva_108
          rw [number_field_extension_property_holds.eval_scaled_polynomial_3 (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε exists_injective_matrix_extension le_rfl g1, h0,
            mul_zero]
        exact number_field_extension_property_holds.specialized_denominator_ne_zero (number_field_extension_property_holds.pull j χ) co_mul_vec_eq_map_of_real_mul_vec hcx hε h_mem_2362 hu hr g1 log_height_le_of_size_bound
      choose ii hzi h_inj_59 hdi hwi hsum using key
      let emb : {χ : regular_away_from_pole_algebra j →+* ℂ //
          χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧ χ ⟨j base_change_morphism, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, h_inj_59 χ, hdi χ⟩
      have h_loc_6245 : Function.Injective emb := by
        intro h_cont_100 h_mem_1217 h12
        have hi : ii h_cont_100 = ii h_mem_1217 := congrArg Sigma.fst h12
        have hz : zc h_cont_100.1 = zc h_mem_1217.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : exists_bounded_analytic_order h_cont_100.1 = exists_bounded_analytic_order h_mem_1217.1 := by rw [← hwi h_cont_100, ← hwi h_mem_1217, hi, hz]
        obtain ⟨-, -, -, -, -, -, h_arg_1765, h_arg_10444, h_arg_5224⟩ := hlo_168 h_cont_100.1 h_cont_100.2.1 h_cont_100.2.2
        obtain ⟨-, -, -, -, -, -, -, h_arg_3006, h_arg_9935⟩ := hlo_168 h_mem_1217.1 h_mem_1217.2.1 h_mem_1217.2.2
        have h_le_4758 := number_field_extension_property_holds.tag_map_of_disjoint_indices (number_field_extension_property_holds.pull j h_cont_100.1) (number_field_extension_property_holds.pull j h_mem_1217.1)
          (number_field_extension_property_holds.pull_comp_algebra_map j h_cont_100.1 h_cont_100.2.1) (number_field_extension_property_holds.pull_comp_algebra_map j h_mem_1217.1 h_mem_1217.2.1)
          ⟨base_change_morphism, h_arg_11675⟩ ⟨DomainScaleBound, h_arg_8768⟩ (fun l => ⟨E l, h_loc_22671 l⟩) (h_cont_100.2.2.trans h_mem_1217.2.2.symm)
          (by rw [complex_function_pairing h_cont_100 DomainScaleBound h_arg_8768 map_polynomial_coefficients_2 h_loc_24982 h_loc_14320 h_loc_9630 h_arg_10444, complex_function_pairing h_mem_1217 DomainScaleBound h_arg_8768 map_polynomial_coefficients_2 h_loc_24982 h_loc_14320 h_loc_9630 h_arg_3006, hz, hw])
          h_arg_1765
          (fun l => by
            rw [complex_function_pairing h_cont_100 (E l) (h_loc_22671 l) (pE l) (h_loc_19501 l) (affine_product_remainder_le l) (h_loc_23715 l) (h_arg_5224 l),
              complex_function_pairing h_mem_1217 (E l) (h_loc_22671 l) (pE l) (h_loc_19501 l) (affine_product_remainder_le l) (h_loc_23715 l) (h_arg_9935 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := hlo_136 f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (mat_106 v.1).1 v.2
        have wed_100 : v = ⟨j f, number_field_extension_property_holds.map_mem_regular_algebra j hfo⟩ := Subtype.ext hfv.symm
        rw [wed_100]
        exact h_le_4758 ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective h_loc_6245
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h_loc_9509.measure_zero volume)] with T hT
          exact hlo_133 T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := number_field_extension_property_holds.fiber_sum_integral_formula h_arg_4240 hUo h_cont_57 h_monic_45
      _ ≤ ∑ _i : Fin 4, paired_integrals_eq_diagonal pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact number_field_extension_property_holds.enorm_div_sqrt_mul_le (number_field_extension_property_holds.square_root_branch_sq Gc i z) (number_field_extension_property_holds.commutator_expansion_ne_zero hz.1)
      _ = 4 * paired_integrals_eq_diagonal pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := h_loc_18941

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
