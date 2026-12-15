import P.FgAdjoinAndIsTranscendenceBasis_M34686

namespace ind_102.FormalPointLifts

open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {p : ℕ}

theorem valuation_base_change_of_order_one (j : K →+* Ω) (O : ValuationSubring K) (x : K) :
    j x ∈ j '' (O : Set K) ↔ x ∈ O := j.injective.mem_set_image

theorem lie_transform_mul_vec (j : K →+* Ω) (O : ValuationSubring K) (x : K) :
    (j x ≠ 0 ∧ (j x)⁻¹ ∈ j '' (O : Set K)) ↔ 1 ≤ O.valuation x := by
  rw [← map_inv₀, valuation_base_change_of_order_one, _root_.map_ne_zero, ← O.valuation_le_one_iff]
  by_cases h : x = 0
  · simp [h]
  · rw [O.valuation.one_le_val_iff h, and_iff_right h]

theorem polynomial_relation_of_independent_subfamily (n : ℕ) (w : ℕ → K) : ∃ f : K[X], f.degree < n ∧ (∀ i < n, f.coeff i = w i) ∧
    ∀ x, f.eval x = ∑ i ∈ Finset.range n, w i * x ^ i :=
  ⟨∑ i ∈ Finset.range n, monomial i (w i),
    (degree_lt_iff_coeff_zero _ _).2 fun m hm => by simp [coeff_monomial, hm],
    fun i hi => by simp [coeff_monomial, hi], fun x => by simp [eval_finsetSum]⟩

theorem approximate_derivation_of_embedding [IsAlgClosed Ω] (j : K →+* Ω) {O : ValuationSubring K} (h : PadicValuationRingConditions p O) (n : ℕ)
    (v : ℕ → Ω) : ApproximateDerivation_1 (p, n) Ω (Set.range j) (j '' (O : Set K)) v := by
  have := h.char
  refine ⟨?_, ?_, ?_, ⟨⟨1, O.one_mem, map_one j⟩, ?_, ?_⟩, ?_, ?_, fun h1 h2 h3 => ?_⟩
  · obtain ⟨f, f1, -, f2⟩ := polynomial_relation_of_independent_subfamily (n + 1) v
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ (n + 1) + f) (by
      rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
      exact_mod_cast n.succ_ne_zero)
    exact ⟨x, by simpa [f2] using hx⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [← hx, ← hy, ← map_inv₀, valuation_base_change_of_order_one, valuation_base_change_of_order_one]
    exact ⟨⟨_, map_add ..⟩, ⟨_, map_mul ..⟩, ⟨_, map_neg ..⟩, ⟨_, rfl⟩, O.mem_or_inv_mem x⟩
  · rintro ⟨x, x1, hx⟩ ⟨y, mixed_anticommutator_eq_scaled_delta, hy⟩
    rw [← hx, ← hy]
    exact ⟨⟨_, O.add_mem _ _ x1 mixed_anticommutator_eq_scaled_delta, map_add ..⟩, ⟨_, O.mul_mem _ _ x1 mixed_anticommutator_eq_scaled_delta, map_mul ..⟩,
      ⟨_, O.neg_mem _ x1, map_neg ..⟩, ⟨_, rfl⟩⟩
  · rw [← map_natCast j, _root_.map_ne_zero]
    exact Nat.cast_ne_zero.2 n.succ_ne_zero
  · rw [← map_natCast j, ← map_inv₀, valuation_base_change_of_order_one]
    exact h.proper
  · rintro ⟨x, x1, hx⟩
    obtain ⟨a, a1, y, mixed_anticommutator_eq_scaled_delta, e⟩ := h.residue x x1
    exact ⟨a, a1, _, ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩, by simp [← hx, e]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, ist_101, y, e⟩ := h.group n x
    obtain ⟨u, hu⟩ := (O.valuation_eq_iff _ _).1 e
    exact ⟨i, Nat.lt_succ_of_le ist_101, _, ⟨y, rfl⟩, _, ⟨_, u.1.2, rfl⟩,
      (lie_transform_mul_vec j O _).2 (O.valuation_unit u).ge, by simp [← hx, ← hu]⟩
  · choose! w tez_100 twm_100 using h1
    obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := polynomial_relation_of_independent_subfamily (n + 2) w
    rw [← twm_100 _ (by simp), lie_transform_mul_vec] at h2 h3
    obtain ⟨b, evr_100, blm_100⟩ := h.root f (fun i => by
      by_cases e : i < n + 2
      · exact f2 i e ▸ tez_100 i e
      · rw [coeff_eq_zero_of_degree_lt (f1.trans_le (by exact_mod_cast not_lt.1 e))]
        exact O.zero_mem) (by rw [f2 _ (by simp)]; exact not_le.1 h2)
      (by rw [f2 _ (by simp)]; exact ((O.valuation_le_one_iff _).2 (tez_100 1 (by simp))).antisymm h3)
    refine ⟨_, ⟨b, rfl⟩, by rw [lie_transform_mul_vec]; exact not_le.2 evr_100, ?_⟩
    rw [← map_zero j, ← blm_100, map_ring_bifiltration_exp_mul_exp, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_mul, map_pow, twm_100 i (Finset.mem_range.1 hi)]

theorem padic_ring_of_valuation_embedding (j : K →+* Ω) {O : ValuationSubring K}
    (h : ∀ n v, ApproximateDerivation_1 (p, n) Ω (Set.range j) (j '' (O : Set K)) v) : PadicValuationRingConditions p O := by
  refine ⟨charZero_of_inj_zero fun n hn => ?_, ?_, fun x hx => ?_, fun n x => ?_,
    fun f h1 h2 h3 => ?_⟩
  · cases n with
    | zero => rfl
    | succ n => exact ((h n 0).2.2.2.1.2.1 (by rw [← map_natCast j, hn, map_zero])).elim
  · rw [← valuation_base_change_of_order_one j, map_inv₀, map_natCast]
    exact (h 0 0).2.2.2.1.2.2
  · obtain ⟨a, a1, _, ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩, e⟩ := (h 0 fun _ => j x).2.2.2.2.1 ⟨x, hx, rfl⟩
    exact ⟨a, a1, y, mixed_anticommutator_eq_scaled_delta, j.injective (by simpa using e)⟩
  · obtain ⟨i, ist_101, _, ⟨y, rfl⟩, _, ⟨u, u1, rfl⟩, mem_subfield_of_algebraic_sequence, e⟩ := (h n fun _ => j x).2.2.2.2.2.1 ⟨x, rfl⟩
    refine ⟨i, Nat.le_of_lt_succ ist_101, y, ?_⟩
    rw [show x = u * ((p : K) ^ i * y ^ (n + 1)) from j.injective (by simpa using e), map_mul,
      ((O.valuation_le_one_iff _).2 u1).antisymm ((lie_transform_mul_vec j O u).1 mem_subfield_of_algebraic_sequence), one_mul]
  · obtain ⟨_, ⟨b, rfl⟩, evr_100, blm_100⟩ := (h f.natDegree fun i => j (f.coeff i)).2.2.2.2.2.2
      (fun i _ => ⟨_, h1 i, rfl⟩) (by rw [lie_transform_mul_vec]; exact not_le.2 h2) ((lie_transform_mul_vec j O _).2 h3.ge)
    rw [lie_transform_mul_vec] at evr_100
    refine ⟨b, not_le.1 evr_100, j.injective ?_⟩
    rw [eval_eq_sum_range' (n := f.natDegree + 2) (by omega)]
    simpa using blm_100

theorem approximate_derivation_iff_integral_family {P O : Set Ω} : (∀ n v, ApproximateDerivation_1 (p, n) Ω P O v) ↔ IntegralProjectiveFamily p P O := by
  constructor
  · intro h
    have h1 := fun x y : Ω => (h 0 fun i => if i = 0 then x else y).2.1
    have h2 := fun x y : Ω => (h 0 fun i => if i = 0 then x else y).2.2.1
    simp only [if_true, one_ne_zero, if_false] at h1 h2
    have h3 := (h 0 0).2.2.2.1.1
    have h4 : (0 : Ω) ∈ O := by simpa using (h2 _ _ h3 (h2 _ _ h3 h3).2.2.1).1
    have h5 : ∀ x ∈ O, x ∈ P := fun x hx => (h2 _ _ hx hx).2.2.2
    let P' : Subfield Ω :=
      { carrier := P
        mul_mem' := fun a b => (h1 _ _ a b).2.1
        one_mem' := h5 _ h3
        add_mem' := fun a b => (h1 _ _ a b).1
        zero_mem' := h5 _ h4
        neg_mem' := fun a => (h1 _ _ a a).2.2.1
        inv_mem' := fun _ a => (h1 _ _ a a).2.2.2.1 }
    let O' : ValuationSubring P' :=
      { carrier := {x | x.1 ∈ O}
        mul_mem' := fun a b => (h2 _ _ a b).2.1
        one_mem' := h3
        add_mem' := fun a b => (h2 _ _ a b).1
        zero_mem' := h4
        neg_mem' := fun a => (h2 _ _ a a).2.2.1
        mem_or_inv_mem' := fun x => (h1 _ _ x.2 x.2).2.2.2.2 }
    have e : O = P'.subtype '' (O' : Set P') :=
      Set.ext fun x => ⟨fun hx => ⟨⟨x, h5 x hx⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy⟩
    have e' : P = Set.range P'.subtype := Subtype.range_coe.symm
    refine ⟨IsAlgClosed.of_exists_root _ fun f f1 f2 => ?_, P', O', rfl, e,
      padic_ring_of_valuation_embedding P'.subtype (by rw [← e, ← e']; exact h)⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero f2.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n f.coeff).1
    refine ⟨x, ?_⟩
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, f1.leadingCoeff, one_mul, hn,
      add_comm]
    exact hx
  · rintro ⟨_, P', O', rfl, rfl, h⟩ n v
    have := approximate_derivation_of_embedding P'.subtype h n v
    rwa [show Set.range P'.subtype = P' from Subtype.range_coe] at this

variable (p) [hp : Fact p.Prime]

def padic_valuation_subring : ValuationSubring ℚ_[p] :=
  { PadicInt.subring p with
    mem_or_inv_mem' := fun x => (le_total ‖x‖ 1).imp id fun h => by
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h }

variable {p}

theorem comap_valuation_le_iff (x y : ℚ_[p]) :
    (padic_valuation_subring p).valuation x ≤ (padic_valuation_subring p).valuation y ↔ ‖x‖ ≤ ‖y‖ := by
  by_cases h : y = 0
  · simp [h]
  rw [← div_le_one₀ (by simpa [pos_iff_ne_zero] using h), ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ← div_le_one (norm_pos_iff.2 h), ← norm_div]
  rfl

theorem canonical_padic_valuation_ring : PadicValuationRingConditions p (padic_valuation_subring p) := by
  have lt : ∀ x, (padic_valuation_subring p).valuation x < 1 ↔ ‖x‖ < 1 := fun x => by
    rw [← map_one (padic_valuation_subring p).valuation, ← not_le, comap_valuation_le_iff, norm_one, not_le]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine ⟨inferInstance, ?_, fun x hx => ?_, fun n x => ?_, fun f f1 f2 map_ring_bifiltration_exp_mul_exp => ?_⟩
  · change ¬ ‖(p : ℚ_[p])⁻¹‖ ≤ 1
    rwa [norm_inv, Padic.norm_p, inv_inv, not_le]
  · obtain ⟨a, a1, a2⟩ := PadicInt.exists_mem_range (p := p) ⟨x, hx⟩
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at a2
    obtain ⟨y, hy⟩ := a2
    exact ⟨a, a1, y, y.2, congrArg Subtype.val (sub_eq_iff_eq_add'.1 hy)⟩
  · by_cases h : x = 0
    · exact ⟨0, n.zero_le, 0, by simp [h]⟩
    have shifted_commutator_sandwich_eq_zero := Int.emod_nonneg x.valuation (b := n + 1) (by omega)
    have mul_106 := Int.emod_lt_of_pos x.valuation (b := n + 1) (by omega)
    refine ⟨(x.valuation % (n + 1)).toNat, by omega, p ^ (x.valuation / (n + 1)), ?_⟩
    rw [le_antisymm_iff, comap_valuation_le_iff, comap_valuation_le_iff, ← le_antisymm_iff, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_add₀ (Nat.cast_ne_zero.2 hp.out.ne_zero), Int.toNat_of_nonneg shifted_commutator_sandwich_eq_zero,
      Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation h]
    push_cast
    rw [Int.emod_add_ediv_mul]
  · obtain ⟨g, rfl⟩ : f ∈ lifts (PadicInt.Coe.ringHom (p := p)) :=
      (lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, f1 i⟩, rfl⟩
    rw [← map_one (padic_valuation_subring p).valuation, le_antisymm_iff, comap_valuation_le_iff, comap_valuation_le_iff,
      ← le_antisymm_iff, norm_one] at map_ring_bifiltration_exp_mul_exp
    rw [lt] at f2
    simp only [coe_mapRingHom, coeff_map] at f2 map_ring_bifiltration_exp_mul_exp
    have k : ‖g.derivative.aeval (0 : ℤ_[p])‖ = 1 := by
      rw [coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, coeff_derivative]
      simpa using show ‖g.coeff 1‖ = 1 from map_ring_bifiltration_exp_mul_exp
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := hensels_lemma (F := g) (a := 0) (by
      rw [k, coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, one_pow]
      exact f2)
    rw [k, sub_zero] at determinant_product_equations_of_fintype
    refine ⟨z, (lt _).2 determinant_product_equations_of_fintype, (eval_map_apply (PadicInt.Coe.ringHom (p := p)) z).trans ?_⟩
    rw [coe_aeval_eq_eval] at map_zeta_ratio_inv_action
    rw [map_zeta_ratio_inv_action, map_zero]

end ind_102.FormalPointLifts

namespace ind_102

theorem exists_computable_integral_projective_family : ∃ affine_relation_system_and : ℕ × ℕ → FormalPointLift, Computable (fun x => (affine_relation_system_and x).exists_bounded_projection_code) ∧
    ∀ (p : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (affine_relation_system_and (p, n)).PolynomialTraceRealization P O v) ↔ IntegralProjectiveFamily p P O := by
  obtain ⟨affine_relation_system_and, h1, h2⟩ := FormalPointLifts.approximate_derivation_pair
  exact ⟨affine_relation_system_and, h1, fun p Ω _ P O => by simp only [← h2, FormalPointLifts.approximate_derivation_iff_integral_family]⟩

theorem padic_integral_projective_family (p : ℕ) [Fact p.Prime] :
    IntegralProjectiveFamily p (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) := by
  refine FormalPointLifts.approximate_derivation_iff_integral_family.1 fun n v => ?_
  convert FormalPointLifts.approximate_derivation_of_embedding (algebraMap ℚ_[p] (PadicAlgCl p)) FormalPointLifts.canonical_padic_valuation_ring n v
  exact Set.ext fun _ => ⟨fun ⟨x, e⟩ => ⟨x, x.2, e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩⟩

end ind_102
