import P.EtaleSolution_M34931
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem RationalUltrascale.exists_equal_weight_specialization (σ : RationalUltrascale) {t : ℕ} (s : Fin (t + 1) → σ.Q) (hs : ∀ a ∈ exists_intermediate_field_with_indep_generators s, σ.projective_point_field_condition a) (h0 : s 0 ≠ 0) :
    ∃ y : Fin (t + 1) → σ.Q, y 0 = 1 ∧ (∀ a ∈ exists_intermediate_field_with_indep_generators y, σ.projective_point_field_condition a) ∧ σ.recursive_weight_bound y = σ.recursive_weight_bound s ∧
      (∀ (P : MvPolynomial (Fin (t + 1)) base_field) m, P.IsHomogeneous m → aeval s P = aeval y P * s 0 ^ m) ∧
      ∀ O : ValuationSubring σ.Q, (∀ a, O.valuation (y a) = 1) → sup_coordinate_valuation O s = O.valuation (s 0) := by
  refine ⟨(s 0)⁻¹ • s, inv_mul_cancel₀ h0, ?_, σ.torsion_update_identity s (inv_ne_zero h0), fun P m h => ?_, fun O h => ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact hs _ ⟨i, j, mul_div_mul_left _ _ (inv_ne_zero h0)⟩
  · rw [E291425.aeval_smul_of_homogeneous_3 h, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  · refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.le_sup (f := fun a => O.valuation (s a)) (Finset.mem_univ 0))
    rw [← mul_inv_cancel_left₀ h0 (s a), map_mul]
    exact (congrArg _ (h a)).trans_le (mul_one _).le
theorem exists_auxiliary_polynomial_of_no_factor (hV : arithmetic_valuation_hypothesis_3) (t : ℕ) : ∃ C : ℕ, ∀ A : Set (MvPolynomial (Fin (t + 1)) base_field), (∀ P ∈ A, ∃ m, P.IsHomogeneous m) →
    (∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) → (∃ P ∈ A, P ≠ 0) → 0 < t → ∃ (G : MvPolynomial (Fin (t + 1)) base_field) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (σ : RationalUltrascale) (s : Fin (t + 1) → σ.Q), (∀ a ∈ exists_intermediate_field_with_indep_generators s, σ.projective_point_field_condition a) → aeval s G ≠ 0 →
      σ.auxiliary_quartic_bounds.mass {q | ∀ P ∈ A, (σ.auxiliary_quartic_bounds.O q).valuation (aeval s P) < sup_coordinate_valuation (σ.auxiliary_quartic_bounds.O q) s ^ P.totalDegree} ≤ C * σ.recursive_weight_bound s := by
  refine ⟨2 * t + 3, fun A h1 h2 _ _ => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := exists_homogeneous_auxiliary_polynomial hV A h1 h2
  refine ⟨X 0 * G, 1 + e, mul_ne_zero (X_ne_zero _) a1, (isHomogeneous_X _ _).mul a2, fun σ s hs h => ?_⟩
  rw [map_mul, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨y, frame_residual, evr_100, blm_100, def_100, par_102⟩ := σ.exists_equal_weight_specialization s hs h.1
  rw [← blm_100]
  refine le_trans ?_ (a3 σ y frame_residual evr_100 (left_ne_zero_of_mul (def_100 G e a2 ▸ h.2)))
  refine σ.matrix_sequence_hom_mono _ _ fun q hq hu P hP => ?_
  rcases eq_or_ne P 0 with rfl | P0
  · simp
  obtain ⟨m, hm⟩ := h1 P hP
  have : (σ.quotient_valuation_subring q).valuation (aeval s P) < sup_coordinate_valuation (σ.quotient_valuation_subring q) s ^ P.totalDegree := hq P hP
  rwa [def_100 P m hm, hm.totalDegree P0, par_102 _ hu, map_mul, map_pow,
    mul_lt_iff_lt_one_left (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h.1)) _)] at this
theorem sq_le_sum_norm_pow_sq (hV : arithmetic_valuation_hypothesis_3) (t : ℕ) : ∃ C : ℕ, ∀ (H : MvPolynomial (Fin (t + 1)) base_field) (m : ℕ), H.IsHomogeneous m → Squarefree H →
    ∀ (σ : RationalUltrascale) (s : Fin (t + 1) → σ.Q), (∀ a ∈ exists_intermediate_field_with_indep_generators s, σ.projective_point_field_condition a) → trdeg_of_independent_coordinate_polynomials base_field (exists_intermediate_field_with_indep_generators s) = t → s ≠ 0 →
      σ.auxiliary_quartic_bounds.mass {q | (σ.auxiliary_quartic_bounds.O q).valuation (aeval s H) ≤
        (σ.auxiliary_quartic_bounds.O q).valuation (σ.auxiliary_quartic_bounds.ϖ q) ^ 2 * sup_coordinate_valuation (σ.auxiliary_quartic_bounds.O q) s ^ m} ≤ C * σ.recursive_weight_bound s := by
  classical
  refine ⟨2 * t + 3 + (2 * t + 3), fun H m hH hq σ s hs ht s0 => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := exists_homogeneous_auxiliary_polynomial hV (insert H (Set.range fun i => pderiv i H)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨m, hH⟩, ⟨_, hH.pderiv⟩]) fun β hβ => by
      by_cases h : β ∣ H
      exacts [(not_dvd_partial_derivative hβ hq h).elim fun i h => ⟨_, .inr ⟨i, rfl⟩, h⟩, ⟨H, .inl rfl, h⟩]
  obtain ⟨G', e', c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_homogeneous_valuation_test hV (Finset.univ.image fun i : Fin t => Function.update (fun a => X a.succ) i H)
  have h0 : s 0 ≠ 0 := by simpa using aeval_homogeneous_ne_zero ht s0 (isHomogeneous_X base_field 0) (X_ne_zero _)
  obtain ⟨y, frame_residual, evr_100, blm_100, def_100, par_102⟩ := σ.exists_equal_weight_specialization s hs h0
  rw [← blm_100, Nat.cast_add, add_mul]
  refine (σ.matrix_sequence_hom_mono _ _ fun q hq => or_iff_not_imp_right.2 fun h hu => ?_).trans ((σ.matrix_sequence_union_le_add _ _).trans (add_le_add
    (a3 σ y frame_residual evr_100 (left_ne_zero_of_mul (def_100 G e a2 ▸ aeval_homogeneous_ne_zero ht s0 a2 a1)))
    (curve_point_vanishing_of_fiber_hypotheses σ y frame_residual evr_100 (left_ne_zero_of_mul (def_100 G' e' c2 ▸ aeval_homogeneous_ne_zero ht s0 c2 c1)))))
  have l : (σ.quotient_valuation_subring q).valuation (aeval s H) ≤ (σ.quotient_valuation_subring q).valuation (σ.quotient_coord q) ^ 2 * sup_coordinate_valuation (σ.quotient_valuation_subring q) s ^ m := hq
  rw [def_100 H m hH, par_102 _ hu, map_mul, map_pow,
    mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h0)) _)] at l
  obtain ⟨p, hp, hp'⟩ := (σ.quotient_valuation_subring_over_base q).exists_prime_of_valuation fun a => ((σ.quotient_valuation_subring q).valuation_le_one_iff _).1 (hu a).le
  have d0 : H ∈ p := (hp' H).2.1.2 (l.trans_lt (pow_lt_one₀ zero_le (σ.quotient_valuation_le_coordinate q).2.1 two_ne_zero))
  have d1 : ∀ i : Fin t, pderiv i.succ H ∈ p := fun i => by_contra fun e => h fun _ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (polynomial_double_update i i H H).1.symm ▸ (hp' _).2.2.1 e, by
      rw [map_prod]
      exact (Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {i}) fun a _ _ => (hp' _).1).trans
        (by simpa using l)⟩
  have d2 : pderiv 0 H ∈ p := (hp.mem_or_mem (x := X 0) (by
    have := hH.sum_X_mul_pderiv
    rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq] at this
    exact this ▸ sub_mem (nsmul_mem d0 m) (sum_mem fun i _ => p.mul_mem_left _ (d1 i)))).resolve_left
      ((hp' _).2.2.2 (by simp [frame_residual]))
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [(hp' _).2.1.1 d0, (hp' _).2.1.1 (Fin.cases d2 d1 i)]
theorem uniform_homogeneous_valuation_bound (hV : arithmetic_valuation_hypothesis_3) (t : ℕ) : ∃ C : ℕ, ∀ (β : MvPolynomial (Fin (t + 1)) base_field) (m : ℕ), β.IsHomogeneous m →
    (∀ i, β.coeff (Finsupp.single i m) ≠ 0) → ∀ (σ : RationalUltrascale) (s : Fin (t + 1) → σ.Q), (∀ a ∈ exists_intermediate_field_with_indep_generators s, σ.projective_point_field_condition a) →
    trdeg_of_independent_coordinate_polynomials base_field (exists_intermediate_field_with_indep_generators s) = t → s ≠ 0 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → σ.Q) (g : κ → σ.Q) (e e' r : ℕ), a ≠ 0 →
    (∀ O : ValuationSubring σ.Q, Over base_field O → sup_coordinate_valuation O g * sup_coordinate_valuation O a ≤ sup_coordinate_valuation O s ^ (e + e') ∧ (sup_coordinate_valuation O a ≤ sup_coordinate_valuation O s ^ e ∨
      ∃ i δ, aeval (Function.update s i (s i - δ)) β = 0 ∧ sup_coordinate_valuation O a * O.valuation δ ^ r ≤ sup_coordinate_valuation O s ^ (e + r))) →
    σ.recursive_weight_bound a ≤ (e + C * r) * σ.recursive_weight_bound s + C * r * σ.auxiliary_quartic_bounds.mass {q | sup_coordinate_valuation (σ.auxiliary_quartic_bounds.O q) g < sup_coordinate_valuation (σ.auxiliary_quartic_bounds.O q) s ^ e'} := by
  refine ⟨2 * (t + 1), fun β m hβ hc σ s hs ht s0 ι κ _ _ a g e e' r ha h => ?_⟩
  obtain ⟨Ω, _, _, c, z, hz, rfl⟩ := cone_coordinate_lifting σ s hs ht s0
  have hO : ∀ i, c.s i ∈ z.O := fun i => (z.O.valuation_le_one_iff _).1 (hz.unit i).le
  have h_ne_zero_720 := aeval_homogeneous_ne_zero ht s0 hβ fun e => hc 0 (by rw [e]; rfl)
  have h0 : z.val (c.s 0) ≠ 0 := (z.valuation_residue_compatibility (hO 0) (hO 0) 0).2.2.2.1.2 (hz.unit 0)
  have hd : ∀ i n, aev_100 c.D (List.replicate n i) (aeval c.s β) = aeval c.s ((pderiv i)^[n] β) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (congrArg (c.D i) ih).trans ?_
      simp [derivation_aeval_chain_rule, c.dual]
  obtain ⟨B, _, j, u, hb, hf⟩ := c.frames hV hz (fun _ : Unit => aeval c.s β) (fun _ => m) (fun _ => by
    rw [zpow_natCast, div_eq_inv_mul, ← inv_pow, ← E291425.aeval_smul_of_homogeneous_3 hβ]
    exact aeval_mem_intermediate_field_1 _ (fun i => c.abs_mul_rat_le_one_of_padic_norm_le ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) β) β.totalDegree
  have pos : ∀ O : ValuationSubring σ.Q, 0 < O.valuation (z.val (c.s 0)) ∧ 0 < sup_coordinate_valuation O (z.val ∘ c.s) := fun O =>
    have p := zero_lt_iff.2 ((map_ne_zero O.valuation).2 h0)
    ⟨p, p.trans_le (Finset.le_sup (f := fun i => O.valuation (z.val (c.s i))) (Finset.mem_univ 0))⟩
  have fin : ∀ (O : ValuationSubring σ.Q) b, sup_coordinate_valuation O a ≤ (O.valuation (j b) * (sup_coordinate_valuation O (z.val ∘ c.s) /
      O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ (2 * r) * sup_coordinate_valuation O (z.val ∘ c.s) ^ e →
      O.valuation (z.val (c.s 0) ^ ((t + 1) * (2 * r))) * sup_coordinate_valuation O a ≤
        O.valuation (j b) ^ (2 * r) * sup_coordinate_valuation O (z.val ∘ c.s) ^ (e + (t + 1) * (2 * r)) := fun O b l => by
    refine (mul_le_mul_right l _).trans_eq ?_
    have := (pos O).1.ne'
    rw [map_pow, mul_pow, ← pow_mul, div_pow, pow_add _ e]
    field_simp
  have plain := fun O hO (l : sup_coordinate_valuation O a ≤ sup_coordinate_valuation O (z.val ∘ c.s) ^ e) => (hf O hO _ _ rfl fun _ => rfl).1.imp fun b q =>
    And.intro q.1 (fin O b (l.trans (le_mul_of_one_le_left' (one_le_pow₀ q.2.1))))
  have m1 := σ.valuation_cover_criterion (z.val ∘ c.s) ha hb (2 * r) 0 _ (pow_ne_zero _ h0) ∅
    {q | sup_coordinate_valuation (σ.quotient_valuation_subring q) g < sup_coordinate_valuation (σ.quotient_valuation_subring q) (z.val ∘ c.s) ^ e'} (fun O h_loc_12522 => ?_) (fun q hq => plain _ (σ.quotient_valuation_subring_over_base q) ?_)
    fun _ h => h.elim
  · rw [Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero] at m1
    refine m1.trans (add_le_add (le_of_eq ?_) (mul_le_mul_left ?_ _))
    · push_cast; ring
    · exact_mod_cast Nat.mul_le_mul_right r (by omega)
  · obtain l | ⟨i, δ, e1, l⟩ := (h O h_loc_12522).2
    · exact (plain O h_loc_12522 l).imp fun _ q => q.2
    obtain ⟨b, q⟩ := (hf O h_loc_12522 _ _ rfl fun _ => rfl).2 () fun e => h_ne_zero_720 (by
      rw [← (z.place_aeval hO β).2, show aeval c.s β = 0 from e]; exact (z.val_eq_hom 0).trans (map_zero _))
    obtain ⟨n, n0, n1, l1⟩ := exists_positive_degree_of_shifted_root O h_loc_12522 β _ i δ e1 h_ne_zero_720
    have exists_square_decomposition_of_quartic := q (List.replicate n i) (by simpa using n1)
    rw [hd, (z.place_aeval hO _).2, (z.place_aeval hO _).2, List.length_replicate, pow_mul] at exists_square_decomposition_of_quartic
    refine ⟨b, fin O b ?_⟩
    rw [pow_mul]
    generalize (O.valuation (j b) * (sup_coordinate_valuation O (z.val ∘ c.s) / O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ 2 = ρ at exists_square_decomposition_of_quartic ⊢
    have exi_119 : sup_coordinate_valuation O (z.val ∘ c.s) ≤ O.valuation δ * ρ := le_of_pow_le_pow_left₀ n0.ne' zero_le (le_of_mul_le_mul_left
      ((mul_le_mul_left l1 _).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_right exists_square_decomposition_of_quartic _).trans_eq (by
        rw [mul_pow]; ac_rfl)))) (zero_lt_iff.2 ((map_ne_zero _).2 h_ne_zero_720)))
    refine le_of_mul_le_mul_right ((mul_le_mul_right (pow_le_pow_left' exi_119 r) _).trans ?_) (pow_pos (pos O).2 r)
    rw [mul_pow, ← mul_assoc, mul_assoc (ρ ^ r), ← pow_add, mul_comm (ρ ^ r)]
    exact mul_le_mul_left l _
  · refine le_of_mul_le_mul_left ((mul_le_mul_left (not_lt.1 hq) _).trans ((h _ (σ.quotient_valuation_subring_over_base q)).1.trans_eq ?_))
      (pow_pos (pos _).2 e')
    rw [pow_add, mul_comm]

end
end ValuedFieldExtensions_6
