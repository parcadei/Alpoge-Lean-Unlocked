import P.ExistsUniformValuationBoundOfIsAlgebra_M65730
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace finite_scale_index.weighted_degree_sequence_condition.IntegralPlaces
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

section
variable [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic K C] (B : Base K C p)
  (L : IntermediateField (prime_intermediate_field K C p) C) [FiniteDimensional (prime_intermediate_field K C p) L]
include B
theorem Base.tendsto_of_flat_valuation_transfer (σ : C ≃ₐ[prime_intermediate_field K C p] C) {r : ℝ} (r1 : r < 1) (h : ∀ y ∈ L, ‖y‖ ≤ 1 → ‖σ y - y‖ ≤ r) : ∀ y ∈ L, σ y = y := by
  obtain ⟨t, t1, ht⟩ := B.frobenius_scaling_of_pow_mem_subring L
  obtain ⟨ϖ, wei_121, tez_100, twm_100⟩ := B.mab_100 (max_lt (max_lt r1 t1) B.lt)
  simp only [max_lt_iff] at tez_100
  have analytic_tensor_entry := B.localized_indicator_weight_sub_eq.trans tez_100.2
  have invariant_period_coefficient := norm_pos_iff.1 analytic_tensor_entry
  have h_loc_8077 : ϖ ∈ L := L.algebraMap_mem ⟨ϖ, wei_121⟩
  have ope_100 : σ ϖ = ϖ := σ.commutes ⟨ϖ, wei_121⟩
  have key : ∀ n : ℕ, ∀ y ∈ L, ‖y‖ ≤ 1 → ‖σ y - y‖ ≤ ‖ϖ‖ ^ n := fun n => by
    induction n with
    | zero => exact fun y a b => (h y a b).trans (r1.le.trans_eq (pow_zero _).symm)
    | succ n ih =>
      intro y a b
      obtain ⟨z, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ht y a b
      have d1 := h z z0 map_zeta_ratio_inv_action
      have d2 := ih z z0 map_zeta_ratio_inv_action
      have d3 := ih _ (div_mem (sub_mem a (pow_mem z0 p)) h_loc_8077) ((norm_div _ _).trans_le
        (div_le_one_of_le₀ (determinant_product_equations_of_fintype.trans tez_100.1.2.le) analytic_tensor_entry.le))
      rw [show σ y - y = ((z + (σ z - z)) ^ p - z ^ p - (σ z - z) ^ p) + (σ z - z) ^ p +
        ϖ * (σ ((y - z ^ p) / ϖ) - (y - z ^ p) / ϖ) by rw [map_div₀, map_sub, map_pow, ope_100, add_sub_cancel]; field_simp; ring,
        pow_succ']
      refine lev_100 (lev_100 ((exists_fraction_of_adjoin_eq B.prime map_zeta_ratio_inv_action (d1.trans r1.le)).trans (mul_le_mul tez_100.2.le d2 (norm_nonneg _) analytic_tensor_entry.le)) ?_)
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left d3 analytic_tensor_entry.le))
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg _) (d1.trans r1.le) B.prime.two_le).trans ((sq _).trans_le
        (mul_le_mul (d1.trans tez_100.1.1.le) d2 (norm_nonneg _) analytic_tensor_entry.le))
  intro y hy
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (‖y‖ + 1)⁻¹) twm_100
  have mixed_anticommutator_eq_scaled_delta : ‖ϖ ^ k * y‖ ≤ 1 := by
    have := (lt_inv_mul_iff₀ (by positivity)).1 (hk.trans_eq (mul_one _).symm)
    rw [norm_mul, norm_pow]
    nlinarith [pow_pos analytic_tensor_entry k]
  refine mul_left_cancel₀ (pow_ne_zero k invariant_period_coefficient) (by_contra fun c => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 c)) twm_100
  exact hn.not_ge (by simpa only [map_mul, map_pow, ope_100] using key n _ (mul_mem (pow_mem h_loc_8077 k) hy) mixed_anticommutator_eq_scaled_delta)
theorem Base.abs_val_form_le {r : ℝ} (r1 : r < 1) : ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ∀ σ : C ≃ₐ[prime_intermediate_field K C p] C, (∃ x ∈ L, σ x ≠ x) → r < ‖σ y - y‖ := by
  classical
  have key : ∀ (S : Finset (C ≃ₐ[prime_intermediate_field K C p] C)) (r : ℝ), r < 1 →
      ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ∀ σ ∈ S, (∃ x ∈ L, σ x ≠ x) → r < ‖σ y - y‖ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun r _ => ⟨1, one_mem _, norm_one.le, by simp⟩
    | insert τ S _ ih =>
      intro r r1
      obtain ⟨ϖ, wei_121, tez_100, twm_100⟩ := B.mab_100 (max_lt (by linarith : (1 + r) / 2 < 1) one_pos)
      obtain ⟨tez_100, analytic_tensor_entry⟩ := max_lt_iff.1 tez_100
      have h_le_6298 : r < ‖ϖ‖ * ‖ϖ‖ := by nlinarith [sq_nonneg (1 - ‖ϖ‖)]
      obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ := ih _ twm_100
      by_cases c : (∃ x ∈ L, τ x ≠ x) → r < ‖τ y - y‖
      · exact ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, Finset.forall_mem_insert _ _ _ |>.2 ⟨c, fun σ a b => lt_trans (by linarith) (y2 σ a b)⟩⟩
      obtain ⟨⟨x, x0, x1⟩, c⟩ := Classical.not_imp.1 c
      obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u ∈ L, ‖u‖ ≤ 1 ∧ ‖ϖ‖ < ‖τ u - u‖ := by
        by_contra! a
        exact x1 (B.tendsto_of_flat_valuation_transfer L τ twm_100 a x x0)
      have e : ∀ σ : C ≃ₐ[prime_intermediate_field K C p] C, σ (y + ϖ * u) - (y + ϖ * u) = σ y - y + ϖ * (σ u - u) := fun σ => by
        rw [map_add, map_mul, show σ ϖ = ϖ from σ.commutes ⟨ϖ, wei_121⟩]; ring
      refine ⟨y + ϖ * u, add_mem frame_residual (mul_mem (L.algebraMap_mem ⟨ϖ, wei_121⟩) u0), lev_100 mixed_anticommutator_eq_scaled_delta (mat_101 twm_100.le u1),
        Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ => ?_, fun σ a b => ?_⟩⟩
      · have : r < ‖ϖ * (τ u - u)‖ := h_le_6298.trans ((mul_lt_mul_of_pos_left mem_subfield_of_algebraic_sequence analytic_tensor_entry).trans_eq (norm_mul _ _).symm)
        rwa [e, add_comm, prime_quotient_substitution_relations ((not_lt.1 c).trans_lt this)]
      · rw [e, prime_quotient_substitution_relations (b := ϖ * (σ u - u)) ((mat_101 le_rfl (functional_sub_le_of_replacement ((B.iso (σ.restrictScalars K) u).trans_le u1) u1)).trans_lt (y2 σ a b))]
        exact lt_trans (by linarith) (y2 σ a b)
  choose τ hτ using ext L
  obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ := key (Finset.univ.image τ) r r1
  refine ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, fun σ ⟨x, x0, x1⟩ => ?_⟩
  have e : ∀ z ∈ L, τ (σ.toAlgHom.comp L.val) z = σ z := fun z hz => hτ _ ⟨z, hz⟩
  rw [← e y frame_residual]
  exact y2 _ (Finset.mem_image_of_mem τ (Finset.mem_univ _)) ⟨x, x0, (e x x0).trans_ne x1⟩
end

theorem exists_ring_equiv_extending {A Ω : Type} [Field A] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] (τ : A ≃+* A) :
    ∃ σ : Ω ≃+* Ω, ∀ a, σ (algebraMap A Ω a) = algebraMap A Ω (τ a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := (hs.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ)).trans hs.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun a => (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap A _ a)).trans ?_⟩
  simp [e]

theorem abs_val_form_le {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (ν : AbsoluteValue Ω ℝ) (K : Subfield Ω) (b : Finset Ω) (r : ℝ)
    (hp : p.Prime) (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν) (lt : ν p < 1)
    (hK : ∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1))
    (iso : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) (hb : ∀ a ∈ b, IsAlgebraic K a) (r1 : r < 1) :
    ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω), ν y ≤ 1 ∧ ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) →
      (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y) := by
  let A := algebraicClosure K Ω
  letI : NormedField A := (ν.comp (algebraMap A Ω).injective).toNormedField
  haveI : IsUltrametricDist A := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => nonarchimedean_sum_le_one_mul x y
  haveI : IsAlgClosed A := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have B : Base K A p := ⟨.reindex_bounded_family hp lt fun a => (hK a a.2).1,
    fun a h => ((hK a a.2).2 h).elim fun c e => ⟨⟨c, e.1⟩, e.2⟩, fun τ x => by
      obtain ⟨σ, hσ⟩ := exists_ring_equiv_extending (Ω := Ω) τ.toRingEquiv
      exact (congrArg ν (hσ x)).symm.trans (iso σ (fun a ha => (hσ (algebraMap K A ⟨a, ha⟩)).trans
        (congrArg Subtype.val (τ.commutes ⟨a, ha⟩))) x (mem_algebraicClosure_iff.1 x.2))⟩
  haveI := (b.finite_toSet.preimage (f := fun x : A => (x : Ω)) Subtype.val_injective.injOn).to_subtype
  haveI := finiteDimensional_adjoin (K := prime_intermediate_field K A p) (S := (fun x : A => (x : Ω)) ⁻¹' b) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ := B.abs_val_form_le (adjoin (prime_intermediate_field K A p) ((fun x : A => (x : Ω)) ⁻¹' b)) r1
  refine ⟨y, ?_, mixed_anticommutator_eq_scaled_delta, fun σ s1 s2 ⟨a, a1, a2⟩ => ?_⟩
  · let T := (Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω)).comap (algebraMap A Ω)
    have k : prime_intermediate_field K A p ≤ T.toIntermediateField fun x => Subfield.subset_closure (.inl (.inl x.2)) :=
      adjoin_le_iff.2 fun z ⟨j, e⟩ => Subfield.subset_closure (.inr ⟨j, congrArg Subtype.val e⟩)
    exact (adjoin_le_iff (T := T.toIntermediateField fun x => k x.2)).2 (fun z hz => Subfield.subset_closure (.inl (.inr hz))) frame_residual
  · let τ := (AlgEquiv.ofRingEquiv (f := σ) fun x : K => s1 x x.2).restrictNormal A
    have t : ∀ x : A, (τ x : Ω) = σ x := AlgEquiv.restrictNormal_commutes _ A
    have k : ∀ x ∈ prime_intermediate_field K A p, τ x = x := fun x hx => by
      induction hx using adjoin_induction with
      | mem z h => exact h.elim fun j e => Subtype.ext ((t z).trans (s2 _ j (congrArg Subtype.val e)))
      | algebraMap a => exact τ.commutes a
      | add a b _ _ x y => rw [map_add, x, y]
      | inv a _ x => rw [map_inv₀, x]
      | mul a b _ _ x y => rw [map_mul, x, y]
    rw [← t]
    exact y2 (AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => k x x.2) ⟨⟨a, mem_algebraicClosure_iff.2 (hb a a1)⟩,
      subset_adjoin _ _ a1, fun e => a2 ((t _).symm.trans (congrArg Subtype.val e))⟩

end
end finite_scale_index.weighted_degree_sequence_condition.IntegralPlaces
