import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.ExistsFactorialMultipleRepresentation_M52044
import P.PeriodFunctionNeg_M95308

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple is_dependent_over_set Matrix ComplexTorusAction

open private Wei_100.vanish_int_smul_of_nat_smul from P.PeriodFunctionNeg_M95308

namespace linear_period_action_of_rank_failure

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)

noncomputable def rational_vector_subgroup (a : V (Fin g)) : AddSubgroup (V (Fin g)) := AddSubgroup.zmultiples a ⊔ X.period_subgroup_locus

noncomputable def translation_subgroup (r : ℕ) (a : V (Fin g)) : AddSubgroup (V (Fin g)) :=
  function_symmetry_subgroup (S := {F | period_function_condition_1 X.Ω X.lattice (r ^ 2) F}) (fun _ h => h.period_function_neg) (rational_vector_subgroup X a)

variable {X}

theorem paired_label_add (ad : paired_label_condition_sub) {σ : Γ} {u u' v v' : V (Fin g)} (hu : X.paired_label_condition σ u u') (wed_100 : X.paired_label_condition σ v v') :
    X.paired_label_condition σ (u + v) (u' + v') := by
  have h₀ := ad _ _ _ X σ _ _ _ _ wed_100 wed_100
  have h₁ := ad _ _ _ X σ _ _ _ _ h₀ wed_100
  simpa using ad _ _ _ X σ _ _ _ _ hu h₁

theorem paired_label_self (un : ideal_class_condition_4) (ad : paired_label_condition_sub) {a : V (Fin g)} (fa : X.preserves_edge_data a) (σ : Γ) {m : V (Fin g)}
    (hm : m ∈ rational_vector_subgroup X a) : X.paired_label_condition σ m m := by
  have h₀ : X.paired_label_condition σ 0 0 := by simpa using ad _ _ _ X σ _ _ _ _ (fa σ) (fa σ)
  let T : AddSubgroup (V (Fin g)) :=
    { carrier := {u | X.paired_label_condition σ u u}
      zero_mem' := h₀
      add_mem' := fun hu wed_100 => paired_label_add ad hu wed_100
      neg_mem' := fun hu => by simpa using ad _ _ _ X σ _ _ _ _ h₀ hu }
  have period {x} (hx : x ∈ X.period_subgroup_locus) : x ∈ T :=
    ((un _ _ _ X σ).1 0 0 x x h₀ (by simpa using hx)).2 (by simpa using hx)
  exact (sup_le (AddSubgroup.zmultiples_le.2 (fa σ)) fun _ => period) hm

theorem mem_of_paired_label (ex : ideal_class_condition) (un : ideal_class_condition_4) (ad : paired_label_condition_sub) {a : V (Fin g)} (fa : X.preserves_edge_data a)
    (r₀ : r ≠ 0) (hr : Even r) {σ : Γ} {y y' : V (Fin g)} (hy : y ∈ translation_subgroup X r a) (h : X.paired_label_condition σ y y') :
    y' ∈ translation_subgroup X r a := by
  intro F hF x hz
  obtain ⟨G, hG, c⟩ := X.exists_galois_period_transform σ⁻¹ r₀ hr hF
  obtain ⟨x', hx⟩ := ex _ _ _ X σ⁻¹ x
  have zero_iff {u u' : V (Fin g)} (h : X.paired_label_condition σ⁻¹ u u') : F u = 0 ↔ G u' = 0 := by
    obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h r r₀ hr
    rw [← (σ⁻¹ : Γ).1.map_eq_zero_iff, hκ F G hF hG c, mul_eq_zero, or_iff_right infinite_place_bounds_1]
  refine (zero_iff (paired_label_add ad hx ((un _ _ _ X σ).2.2 y y' h))).2 (hy G hG x' fun m hm => ?_)
  exact (zero_iff (paired_label_add ad hx (paired_label_self un ad fa σ⁻¹ hm))).1 (hz m hm)

theorem vanishes_on_multiples_closure {F : V (Fin g) → ℂ} (r₀ : r ≠ 0) (hF : period_function_condition_1 X.Ω X.lattice (r ^ 2) F) {a : V (Fin g)}
    (z : ∀ j : ℕ, F (j • a) = 0) {m : V (Fin g)} (hm : m ∈ rational_vector_subgroup X a) : F m = 0 := by
  have h₂ : Wei_100 (2 * k) X.Ω (r ^ 2) F := ⟨hF.1, fun l => by
    have e : ((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l = (k : ℝ) • exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • l) := by
      rw [period_pair_smul_1, smul_smul]
      push_cast
      ring_nf
    rw [e]
    exact (X.weighted_frame_of_homogeneous_eval hF).period _⟩
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hm
  have matrix_transform_complexity := Wei_100.vanish_int_smul_of_nat_smul X.exi_130 (even_two_mul k) (mul_ne_zero two_ne_zero X.ne_zero) h₂
    (pow_ne_zero 2 r₀) z n
  have t := congrFun (hF.2 b hb) (n • a)
  rw [matrix_transform_complexity, trdeg_of_independent_coordinate_polynomials] at t
  exact (mul_eq_zero.1 t).resolve_left (ex_pow_succ_ne_zero _)

end linear_period_action_of_rank_failure

theorem rational_matrix_of_complex : ideal_class_condition → ideal_class_condition_4 → paired_label_condition_sub → linear_period_action_of_rank_failure := by
  intro ex un ad g k Γ X r t a ht r₀ hr fa mul_le_small_rpow
  obtain ⟨F₀, hF₀, z₀, h_arg_14543⟩ : ∃ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F ∧ (∀ j : ℕ, F (j • a) = 0) ∧ F ≠ 0 := by
    simpa [vector_rank_condition] using mul_le_small_rpow
  unfold logarithmic_error_term
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H₀ := linear_period_action_of_rank_failure.translation_subgroup X r a
  let H := H₀.comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (b) : (2 * r : ℝ) • b ∈ H ↔ b ∈ H₀ := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • b ∈ H₀ ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := finite_matrix_identity g (2 * (r * k)) X.Ω H
    {G | Wei_100 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.exi_130
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.weighted_frame_of_homogeneous_eval hF).eval_weighted_homogeneous_scale r₀).exists_derivative_of_vanishing X.exi_130 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun b hb => mul_eq_zero_of_left (hb F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show polynomial_level_bound g (2 * (r * k)) ^ 2 ≤
      polynomial_level_bound t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold polynomial_level_bound
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (polynomial_level_bound t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (polynomial_level_bound t _ ^ 2).factorial = c at hd c₀ ⊢
  have h_loc_4001 {b} (hb : b ∈ linear_period_action_of_rank_failure.rational_vector_subgroup X a) : b ∈ H₀ := fun _ _ _ z => z b hb
  have period {b} (hb : b ∈ X.lattice) : chain_of_injective_reindexing b ∈ H₀ := h_loc_4001 (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)
  replace index {y} (hy : y ∈ H₀) : ∃ l, (c : ℝ) • (y - e y) = (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 hy)
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, period_pair_smul_1, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_outside_lattice_span (e := e) fun l => by
    obtain ⟨b, hb⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (is_rat_lattice_embedding l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent b (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, hb⟩)))
    rw [show chain_of_injective_reindexing (k • b) = k • chain_of_injective_reindexing b from map_nsmul matrix_to_period k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [weierstrass_p_add, period_pair_smul_1, period_pair_smul_1, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  have h_loc_3889 {b : auxiliary_index_type (Fin g)} (hb : chain_of_injective_reindexing b ∈ H₀) : c • b - p (c • b) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index hb
    obtain ⟨b', hb'⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (is_rat_lattice_embedding l)
    convert X.exponent b' (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, hb'⟩) using 1
    refine IntegralPolynomials_4.chain_reindex_injective ?_
    rw [← hp, ← hb', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrix_to_period c _).trans (((congrArg _ (map_sub matrix_to_period _ _)).trans hl).trans
      (map_nsmul matrix_to_period k b').symm)
  have range' (x) : e x ∈ H₀ := (mem _).1 (by rw [← map_smul]; exact range _)
  have h_loc_22920 (b) : chain_of_injective_reindexing (p b) ∈ H₀ := by rw [hp]; exact range' _
  have der_100 {b b' : auxiliary_index_type (Fin g)} (σ : Γ) (hb : chain_of_injective_reindexing b ∈ H₀) (h : X.action σ b = b') : chain_of_injective_reindexing b' ∈ H₀ :=
    linear_period_action_of_rank_failure.mem_of_paired_label ex un ad fa r₀ hr hb ((un _ _ _ X σ).2.1 b b' h)
  have sym_reindex_eq_substitution (b b' : auxiliary_index_type (Fin g)) : sym (chain_of_injective_reindexing b) (chain_of_injective_reindexing b') = auxiliary_polynomial_substitution_1 b b' := by simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]
  refine ⟨p, e, ⟨he.linear.imp fun A hA b => by rw [hp, hA], fun b b' => ?_, fun b => IntegralPolynomials_4.chain_reindex_injective ?_, ?_,
    fun l hl => ?_, fun σ b => ?_⟩, hp, c • a, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_reindex_eq_substitution, ← sym_reindex_eq_substitution, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h_arg_14543 (eq_zero_of_vanishes_on_chain X.exi_130 hF₀.1 fun b => ?_)
    simpa using h_loc_22920 b F₀ hF₀ 0 fun m hm => by simpa using linear_period_action_of_rank_failure.vanishes_on_multiples_closure r₀ hF₀ z₀ hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (h_loc_3889 (period hl))
  · obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • b)))
    refine ⟨c • b₀, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (h_loc_3889 (der_100 σ (h_loc_22920 _) hb₀.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb₀, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨l, hl⟩ := index (h_loc_4001 (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)))
    obtain ⟨b, hb⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (is_rat_lattice_embedding l)
    refine ComplexTorusAction.mem_period_lattice_iff.2 ⟨k • b, X.exponent b (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, hb⟩), ?_⟩
    rw [show chain_of_injective_reindexing (k • b) = k • chain_of_injective_reindexing b from map_nsmul matrix_to_period k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← hl, map_nsmul,
      smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
