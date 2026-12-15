module
public import P.SmallPolynomialMatrixLift_M96245
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial Matrix w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 curve_open_pair_data
open scoped Nat

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem projective_point_field_condition_mono_1 {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : projective_point_field_condition g A) : projective_point_field_condition g' A :=
  ⟨hA.1.trans h, fun m i => effective_form_bound_mono h (hA.2 m i)⟩

theorem SmallPolynomialMatrixLift.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : SmallPolynomialMatrixLift w g ta tb D)
    (h : g ≤ g') : SmallPolynomialMatrixLift w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨projective_point_field_condition_mono_1 h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.matrix_action_apply_mem k).1, (hD.matrix_action_apply_mem k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.tb_mem_interval l).1, (hD.tb_mem_interval l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem invariant_siegel_family_sum {E : FinitelyIndexedField} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.Inv_100 s y) (hw : E.Inv_100 s w) : E.Inv_100 (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, effective_form_bound_mono (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, effective_form_bound_mono (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def level_subring_generator (N : ℕ) (i : ι) : generated_subring_at_level N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem coe_aeval_generated_subring (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (level_subring_generator w N) P : generated_subring_at_level N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (level_subring_generator w N) (generated_subring_at_level N w).subtype.toIntAlgHom) P

theorem is_unit_of_dvd_level (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : generated_subring_at_level N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem polynomial_condition_of_nonzero_level (hN : N ≠ 0) : bounded_weights N (level_subring_generator w N) := by
  have key : ∀ b ∈ generated_subring_at_level N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [coe_aeval_generated_subring, ← hP]; simp)⟩

end Away

theorem quadratic_le_double_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.weight_lt_of_boundary_bound g).trans_le (hG.1 h)
  exact hG.mat_101 (two_mul g ▸ hG.lev_100 h h) h₁

theorem ideal_condition_of_rank_one_relations (exists_det_difference_representation : bounded_specialized_kernel_generators) (hrel : ker_aeval_eq_span_of_specialization)
    (hcomp : scaled_polynomial_vector_mem_kernel) (hgen : exists_small_matrix_lift_with_range) (h_loc_371 : exists_complex_with_kernel_lifts)
    {G G' : ℕ → ℕ} (h_loc_18270 : theta_locus_at 1 G G') (h_arg_5671 : multivariate_polynomial_condition_6 G) (hR : RankOneRootRelations G) :
    witt_growth_of_homogeneous_siegel_kernel G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := h_loc_18270.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.iterate_le_size_add_mul (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.iterate_le_jump_1 (x := x) (hy.2.1.trans (hG.le_iterate_of_growth _ _))
      (hG.iterate_le_size_add_mul (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.iterate_le_size_add_mul (by omega) le_rfl).trans (h_loc_18270.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : generated_subring_at_level N w) := fun h =>
    is_unit_of_dvd_level w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.iterate_le_size_add_mul (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have h_le_634 := is_unit_of_dvd_level w hN dvd_rfl
  have hB := polynomial_condition_of_nonzero_level w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.apply_le_iterate_succ (hG.lev_100 (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, h_arg_4099⟩ := hR E (s + s) _ _ (invariant_siegel_family_sum hy hw)
  obtain ⟨h, hh, h_arg_1810⟩ := hR E s _ w hw
  have depth_mul_dist_le : 𝔞 = Ideal.span (Set.range fun j => specialise_1 c (level_subring_generator w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (level_subring_generator w N) y f hB h_le_634
      (hunit ((hle hs₂ (by omega)).trans (hG.weight_lt_of_boundary_bound _).le)) (fun j => (hf j).1) h_arg_4099
  obtain ⟨n, scaled_matrix_product_expansion, D, hD, h_loc_4534⟩ := hgen c ι _ (level_subring_generator w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v wed_100 d l _ => by
      unfold scaled_polynomial_vector
      split_ifs
      exacts [hhom _ (wed_100 l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.lev_100 (hs₂.trans' (hG.weight_lt_of_boundary_bound (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => effective_form_bound_mono (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, depth_mul_dist_le,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, hlo_166, hdiff, hex, hP⟩ := h_loc_371 c (generated_subring_at_level N w) (Fintype.card c)
    (fun j _ _ ta tb D => SmallPolynomialMatrixLift (level_subring_generator w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := exists_det_difference_representation G h_arg_5671 c ι _ _ N (G s)! (x j) a b (level_subring_generator w N) h A
        hB h_le_634 (hunit ((hle hs₁ (by omega)).trans (hG.weight_lt_of_boundary_bound _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [coe_aeval_generated_subring]; exact (hh i).1),
          effective_form_bound_mono (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => h_arg_1810 F (by
          rw [RingHom.mem_ker, ← coe_aeval_generated_subring w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, scaled_matrix_product_expansion, D', hD', h_arg_14690⟩ := hgen c ι _ (level_subring_generator w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (specialise_1 c (level_subring_generator w N))).mulVecLin) A'
        (fun l => ⟨(hD.tb_mem_interval l).1,
          (hD.tb_mem_interval l).2.trans (Int.ofNat_le.mpr (hG.weight_lt_of_boundary_bound _).le)⟩)
        (fun v wed_100 d => hcomp c _ _ _ ta tb _ hD.homogeneous v wed_100 d) hA' hiff
      exact ⟨n, scaled_matrix_product_expansion, D', hD'.mono (quadratic_le_double_iterate hG (hG.apply_le_iterate_succ le_rfl)), h_arg_14690⟩)
    1 n _ scaled_matrix_product_expansion D (hD.mono (quadratic_le_double_iterate hG le_rfl))
  refine successor_polynomial_condition _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, hlo_166, fun v => ?_⟩
    (fun j hj => signed_degree_admissible_of_exact (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).matrix_action_apply_mem l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.weight_lt_of_boundary_bound _).trans_le ((hG.iterate_le_size_add_mul (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (h_loc_4534 _).mpr ⟨_, rfl⟩ _ trivial
  · intro wed_100
    obtain ⟨z, hz⟩ := (h_loc_4534 (v ∘ Fin.cast h₀.symm)).mp fun k _ => wed_100 _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end w_arith.AbelianHeights_1.ExplicitInequalities_1
