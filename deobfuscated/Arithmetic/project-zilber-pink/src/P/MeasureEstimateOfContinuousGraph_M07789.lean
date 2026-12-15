import P.DistLeOfRareResidueError_M06471

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.W
open Matrix Module finite_scale_index.L
open Lie (Sub)
variable {n : ℕ} {L : IntegralLieBracket n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : complex_coordinate_condition n ℝ}

variable (L) in
abbrev valuation_bound_polynomial_eval (v : complex_coordinate_condition n K) : WeightedIrreducibilityBounds n K := LinearMap.ker ((dotProductBilin K K).flip (scaled_mul_mem_filtration L K *ᵥ v))
theorem eq_zero_of_top_le_eval (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {v : complex_coordinate_condition n K} (h : ⊤ ≤ valuation_bound_polynomial_eval L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero blo_104) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem scaled_pairing_comm (x y : complex_coordinate_condition n K) : x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = y ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ x := by rw [dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, trace_mul_comm]

theorem invariant_subspace_reduction (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {U : WeightedIrreducibilityBounds n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (complex_coordinate_condition n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : WeightedIrreducibilityBounds n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩, homogeneous_relation_matrix⟩ := (wellFounded_gt (α := WeightedIrreducibilityBounds n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := exists_iterate_eq_bot_of_nilpotent power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := K) blo_104
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_lie_stabilizer L N
  have l1 : N ≤ Q := fun x a => (definable_formula_exists_arrays x).2 (power_growth_estimate_of_le_pow x a)
  have exists_square_decomposition_of_quartic : N ≤ o Q := fun x a => (def_101 _ x).2 fun z b => (dot_killing_mul_vec_eq_trace_2 _ _).trans (trace_eq_zero_of_filtration_shift (fun k => (span_adjoint_action L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact ad_mem_iterate ((definable_formula_exists_arrays z).1 b) (fun _ _ => Submodule.mem_top) _ _ (ad_mem_iterate_succ k x a v c))
  have exi_119 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (def_101 _ _).2 fun w c =>
    neg_eq_zero.1 ((ad_skew_adjoint z w x).symm.trans ((def_101 _ x).1 b _ (bracket_quadratic_form_le z a w c)))
  have exists_affine_fourth_power_repr : Q ⊓ o Q = N := ((le_inf l1 exists_square_decomposition_of_quartic).eq_of_not_lt (homogeneous_relation_matrix _ ⟨n1.trans (le_inf l1 exists_square_decomposition_of_quartic), fun x a z b =>
    ⟨bracket_quadratic_form_le x a.1 z b.1, exi_119 x a.1 z b.2⟩, fun x a => ad_nilpotent_of_orthogonal blo_104 ((definable_formula_exists_arrays x).1 a.1) fun w c => (def_101 _ x).1 a.2 w ((definable_formula_exists_arrays w).2 c),
    fun z a x b => ⟨bracket_quadratic_form_le z ((definable_formula_exists_arrays z).2 (eight_mul_sq_le_add_three_cube z a)) x b.1, exi_119 z ((definable_formula_exists_arrays z).2 (eight_mul_sq_le_add_three_cube z a)) x b.2⟩⟩)).symm
  have count_le_succ_height_mul_pi : ∀ k, (span_adjoint_action L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => exists_affine_fourth_power_repr.le ⟨(definable_formula_exists_arrays v).2 fun x b => ad_mul_vec_eq_neg_swap v x ▸ neg_mem (c (ad_mem_iterate_succ k x b v a)),
        antitone_iterate_submodule (fun x b => exi_119 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := exists_ad_weight_decomposition blo_104 (e N) (fun x a z b => (def_101 _ z).1 (exists_square_decomposition_of_quartic b) x (l1 a)) fun z c =>
    (definable_formula_exists_arrays z).1 ((ist_100 Q).le ((def_101 _ z).2 fun x a => c x (count_le_succ_height_mul_pi m ((e _).trans_le bot_le) a)))
  have mul_vec_eq_zero_iff_of_intertwining : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ valuation_bound_polynomial_eval L y :=
    fun {i j y} d b x a => by
      have := ad_skew_adjoint (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (bracket_quadratic_form_le h ((definable_formula_exists_arrays h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (eq_zero_of_top_le_eval blo_104 (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (scaled_pairing_comm y x).trans ((def_101 _ y).1 (exists_square_decomposition_of_quartic (up k p c)) x a.1)
        refine mul_vec_eq_zero_iff_of_intertwining (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => eq_zero_of_top_le_eval blo_104 (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (scaled_pairing_comm y x).trans (h2.trans_le (iSup₂_le fun j p => mul_vec_eq_zero_iff_of_intertwining (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => mul_vec_eq_zero_iff_of_intertwining (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (ad_mul_vec_eq_neg_swap z h)).mpr (neg_mem (hQ ((definable_formula_exists_arrays z).2 (eight_mul_sq_le_add_three_cube z a))))))
      (eight_mul_sq_le_add_three_cube z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := antitone_iterate_submodule power_growth_estimate_of_le_pow (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (ad_mem_iterate hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, ad_mem_iterate_succ k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [ad_sub_1, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : WeightedIrreducibilityBounds n K}
  (s : Sub L S) (h : level_lattice_pair L (dist_le_of_rare_residue_error φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | GeneratedFunctionAlgebra O z ∧ ∃ c, IntegralMatrixRealization c (ad L K z)})
include hQ s h it
theorem measure_estimate_of_continuous_graph (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ a ∈ Z, com_120 L a (Z ⊔ S)) {P Q : WeightedIrreducibilityBounds n F} (l : Q ≤ P)
    (p : ∀ x ∈ (dist_le_of_rare_residue_error φ hs Z ∪ dist_le_of_rare_residue_error φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : complex_coordinate_condition n O, m - φ ∘ c ∈ Q ∧ com_120 L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, homogeneous_relation_matrix⟩ := (wellFounded_gt (α := WeightedIrreducibilityBounds n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : complex_coordinate_condition n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := h.exists_invariant_representative_mod_subspace l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h map_zeta_ratio_inv_action
    exact ⟨c, determinant_product_equations_of_fintype, e⟩⟩
  refine ⟨c, g.1, fun b q => (ad_mul_vec_eq_neg_swap _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, k, unit_equation_ratio_height_le⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : complex_coordinate_condition n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, determinant_product_equations_of_fintype i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : complex_coordinate_condition n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t integral_matrix_hypotheses_of_growth ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← map_commutator_expansion]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, map_zeta_ratio_inv_action, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← map_commutator_expansion]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, exists_section_derivative_matrix, d2 x a, ad_mul_vec_eq_neg_swap x, show ad L K _ *ᵥ x = 0 from prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ map_zeta_ratio_inv_action x (t2 a)]
      simp [ad_zero_2]
    · rw [Finset.prod_insert integral_matrix_hypotheses_of_growth, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (homogeneous_relation_matrix (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left map_zeta_ratio_inv_action)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ matrix_to_derivation_polynomial L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [IntegralMatrixRealization, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at unit_equation_ratio_height_le
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, unit_equation_ratio_height_le, zero_mulVec, smul_zero]

theorem lie_word_functional_of_index_bounds (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (hU : level_lattice_pair L U) (l : S ≤ U) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ a ∈ Z, com_120 L a (Z ⊔ U))
    (fx : ∀ a, com_120 L a (Z ⊔ S) → com_120 L a U) : EquivariantThetaMap L O 1 U := equivariant_theta_map_of_nondegenerate (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, def_101, -⟩ := exists_involutive_orthogonal_complement (K := F) blo_104
  have u := ad_mul_vec_mem_1 (φ := φ) (hs := hs) hU.1
  have le : dist_le_of_rare_residue_error φ hs S ≤ dist_le_of_rare_residue_error φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ dist_le_of_rare_residue_error φ hs Z, ∀ b ∈ dist_le_of_rare_residue_error φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ad_mul_vec_eq_zero_map (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ p _ (Submodule.mem_sup_right q))
  have v := @measure_estimate_of_continuous_graph _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ dist_le_of_rare_residue_error φ hs U, ∀ b ∈ dist_le_of_rare_residue_error φ hs U ⊓ o (dist_le_of_rare_residue_error φ hs U), ad L F a *ᵥ b ∈ dist_le_of_rare_residue_error φ hs U ⊓ o (dist_le_of_rare_residue_error φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (def_101 _ _).2 fun w c =>
      neg_eq_zero.1 ((ad_skew_adjoint a w b).symm.trans ((def_101 _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (ad_span_le_iff.2 r (x := a) p).1
  have r2 := fun a p => ad_mem_iterate (u a p) (r a p) 1
  have c := ad_span_le_iff.1 (invariant_subspace_reduction blo_104 (fun a p => r2 a (r1 a p)) (fun a p => ad_nilpotent_of_orthogonal blo_104 (u a (r1 a p)) fun w t =>
    (scaled_pairing_comm _ _).trans ((ad_span_le_iff (V := dist_le_of_rare_residue_error φ hs U ⊓ o (dist_le_of_rare_residue_error φ hs U)) (Q := valuation_bound_polynomial_eval L w)).2 (fun a p b q => (ad_skew_adjoint a b w).trans (neg_eq_zero.2 ((scaled_pairing_comm _ _).trans
      ((def_101 _ b).1 q.2 _ (ad_mul_vec_eq_neg_swap a w ▸ neg_mem (t a p)))))) p)) (A := dist_le_of_rare_residue_error φ hs Z ∪ dist_le_of_rare_residue_error φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ ad_mul_vec_eq_zero_map (fx _ c2 _ t.1)⟩)
  refine eq_zero_of_top_le_eval blo_104 fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := valuation_bound_polynomial_eval L x) le_top (fun b p w _ => (ad_skew_adjoint b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (def_101 _ x).2 fun w t => (scaled_pairing_comm _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ scaled_mul_mem_filtration L O *ᵥ d = 0 := Subtype.ext ((map_scaled_matrix O.subtype x d).trans (hU.eq_zero_of_orthogonal_brackets (Q := valuation_bound_polynomial_eval L (O.subtype ∘ d))
    (fun a p b _ => (ad_skew_adjoint a b _).trans (by
      rw [ad_mul_vec_eq_neg_swap a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ valuation_bound_polynomial_eval L (φ ∘ x) from (scaled_pairing_comm _ _).trans
    ((map_scaled_matrix φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end finite_scale_index.BinaryPolynomial_1.W
