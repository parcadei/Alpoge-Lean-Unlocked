import P.PrescribedLocalFactors_M05961
import P.TranslatedFrameEstimateOfSeparation_M19397

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (complex_matrix_space g)} {F G H : V (Fin g) → ℂ}
  {a a' a'' : auxiliary_index_type (Fin g)}

private theorem TranslatedFrame.right (h : TranslatedFrame (v * u) n a a'') (k : TranslatedFrame u n a a') : TranslatedFrame v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem TranslatedFrame.polarization_comparison (h : TranslatedFrame v n a a') (one : u * v = 1) : TranslatedFrame u n a' a :=
  TranslatedFrame.right (one ▸ rfl) h

private theorem PrescribedLocalFactors.mul (h : PrescribedLocalFactors τ v G H) (k : PrescribedLocalFactors σ u F G) : PrescribedLocalFactors (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := exists_translated_frame u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.target_nonneg_and_le (by positivity) ha) (p.right q)]

private theorem PrescribedLocalFactors.exi_104 (h : PrescribedLocalFactors σ u F G) (one : u * v = 1) : PrescribedLocalFactors σ⁻¹ v G F := fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.target_nonneg_and_le (by positivity) ha) (p.polarization_comparison one)]
  exact σ.symm_apply_apply _

private theorem semilinear_endomorphism_condition.mul (h : semilinear_endomorphism_condition τ v) (k : semilinear_endomorphism_condition σ u) : semilinear_endomorphism_condition (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := exists_translated_frame u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := exists_translated_frame u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.target_nonneg_and_le (by positivity) ha)
    (q'.target_nonneg_and_le (by positivity) hb) (p.right q) (p'.right q')]

private theorem semilinear_endomorphism_condition.exi_104 (h : semilinear_endomorphism_condition σ u) (one : u * v = 1) : semilinear_endomorphism_condition σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.target_nonneg_and_le (by positivity) ha) (p'.target_nonneg_and_le (by positivity) hb) (p.polarization_comparison one) (p'.polarization_comparison one)]
  exact σ.symm_apply_apply _

theorem semilinear_endomorphism_condition.taylor_substitution_of_scaled_coordinates (h : semilinear_endomorphism_condition σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := exists_translated_frame u m₀ a
    have k : ∀ x : auxiliary_index_type (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : auxiliary_index_type (Fin g)) = x := fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ NondegenerateAdjointRepresentation _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p, ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ NondegenerateAdjointRepresentation _, auxiliary_polynomial_substitution_1 a b ∈ AddSubgroup.zmultiples 1 := fun b hb => by
      obtain ⟨b', q⟩ := exists_translated_frame u m₀ b
      obtain ⟨s, -, hs, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral mem (one_smul ℕ b' ▸ q.target_nonneg_and_le m₀ (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (show ex ((auxiliary_polynomial_substitution_1 a b : ℚ) + (auxiliary_polynomial_substitution_1 a b : ℚ)) = 1 from σ.injective (by
        rw [ex_add, map_mul, e, hs, ← ex_add, ← two_mul, Rat.cast_intCast, ex_even_int, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [auxiliary_polynomial_substitution_1] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [auxiliary_polynomial_substitution_1] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    exact (((finite_place_sum.ControlledFiberMap.torsion_ncard_le (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : complex_matrix_space g) = 0) |>.imp fun _ => And.right
  let e := AddEquiv.ofBijective u ⟨inj, exists_theta_mem_mul_with_smul_identity⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply, AddMonoidHom.ext e.symm_apply_apply⟩

private theorem ex_sum_eq_prod_1 {I : Type} (s : Finset I) (x : I → ℚ) : ex (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, ex (x i) := by
  simp only [ex, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem orbit_action_compatibility {h : ℕ} {I : Type} [Fintype I] [DecidableEq I] [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : ∀ i, Adj_101 (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (complex_matrix_space g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, semilinear_endomorphism_condition σ (m σ i))
    {F : I → V (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i, period_function_condition_1 (Ω i) (NondegenerateAdjointRepresentation _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, period_function_condition_1 (Ω i) (NondegenerateAdjointRepresentation _) (2 ^ 2) G ∧ PrescribedLocalFactors σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : ComplexTorusAction h 1 ⊤,
      {y : I → complex_matrix_space g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.nor_100.encard := by
  obtain ⟨Q, hQ⟩ := exists_coordinate_projection ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (complex_matrix_space h), ∀ σ y i, Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => complex_matrix_space g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have mat_109 : ∀ {σ n a a'}, TranslatedFrame (A σ) n a a' → ∀ i,
      TranslatedFrame (m σ i) n (translated_frame_estimate_of_separation ε (σ⁻¹ • i) a) (translated_frame_estimate_of_separation ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : auxiliary_index_type (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ NondegenerateAdjointRepresentation (Fin h) → ∀ i, n • translated_frame_estimate_of_separation ε i a ∈ NondegenerateAdjointRepresentation (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨assembled_period_matrix ε Ω, NondegenerateAdjointRepresentation _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩, adjoint_orbit_approximation_reindex ε h_mem_2487, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ => ⟨2, two_ne_zero, _, product_translated_frames_ne_zero ε F₀, _,
      period_function_prod_1 ε form, period_function_prod_1 ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i => ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨k, k₀, hb⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [translated_frame_separation_estimate ε, translated_frame_separation_estimate ε, ex_sum_eq_prod_1, ex_sum_eq_prod_1, map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _) (mat_109 p i) (mat_109 q i)
  · obtain ⟨n, n₀, ha⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (mat_109 p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem number_field_matrix_condition_holds_3 : torus_action_transfer_to_top := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = NondegenerateAdjointRepresentation _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : ComplexTorusAction g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u h_mem_2487 pair coord using fun i : RingAut ℂ ⧸ Γ => field_point_growth_bound_1 s₀ i.out
  choose v right left using fun i => (pair i).taylor_substitution_of_scaled_coordinates
  have transport : ∀ i F, period_function_condition_1 Ω₀ (NondegenerateAdjointRepresentation _) (2 ^ 2) F →
      ∃ G, period_function_condition_1 (Ω i) (NondegenerateAdjointRepresentation _) (2 ^ 2) G ∧ PrescribedLocalFactors i.out (u i) F G := fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.exists_even_period_witnesses two_ne_zero even_two hF
    choose G hG carry using fun b : FiniteRelationWitnesses (Fin g) (2 * 1) => coord i (exists_coordinate_slice_degree_lt_three b) (MonomialExpansion.smul_coordinate_mem two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (theta_function_space _ _ _).sum_mem fun b _ => (theta_function_space _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ := ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.exists_equivariant_period_action two_ne_zero even_two
  have base : period_function_condition_1 Ω₀ (NondegenerateAdjointRepresentation _) (2 ^ 2) (exists_torsion_scalar_translate Ω₀ 2 0) :=
    X.period_condition_torsion_translate even_two fun l _ => ⟨0, by simp [auxiliary_polynomial_substitution_1]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := orbit_action_compatibility (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) h_mem_2487 (fun σ i => u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one, one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul, _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (semilinear_endomorphism_condition · _) (split σ i)).mp ((pair i).mul (semilinear_endomorphism_condition.mul
      (fun _ n₀ _ _ _ _ => X.ex_auxiliary_substitution_congr n₀) ((pair _).exi_104 (right _)))))
    (fun i z => torsion_translate_ne_zero s₀ two_ne_zero 0 (eq_zero_of_vanishes_on_chain s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
      obtain ⟨a', p⟩ := exists_translated_frame (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k => ⟨k.1, (congrArg (PrescribedLocalFactors · _ _ _) (split σ i)).mp
      (k.2.mul (PrescribedLocalFactors.mul (fun _ n₀ _ _ => X.action_apply_reindexed (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).exi_104 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end NumberFieldEmbeddings_1
