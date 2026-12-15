module
public import P.ExistsIntegralSiegelCoordinates_M45291
public import P.SumWeightedHomogeneousComponents_M32716
public import P.AlgOfSizeMono_M31568
public import P.SupportCardLeOfTotalDegree_M75637
public import P.MapAevalInt_M03213
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : Alg_102 a y x)
    (hab : a ≤ b) : Alg_102 b y x :=
  h.imp fun _ hH => ⟨hH.1, (bombieri_lang_height_conjecture_holds_1 _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem invariant_siegel_family_mono_2 {E : FinitelyIndexedField} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.Inv_100 a w) (hab : a ≤ b) :
    E.Inv_100 b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => alg_111 (h.2.2 l) hab⟩

private theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound a q)
    (hab : a ≤ b) : height_polynomial_bound b q :=
  ⟨h.1.trans hab, fun k => (bombieri_lang_height_conjecture_holds_1 _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : Alg_102 b y 0 := by
  refine ⟨X none, X_ne_zero _, (bombieri_lang_height_conjecture_holds_1 _ Unit 1 b _ 0).1 hb ((bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem alg_of_size_nat_mul {G : ℕ → ℕ} (hG : Num_100 G) (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (E : FinitelyIndexedField) {b n : ℕ} {x : E.K}
    (hx : Alg_102 b E.y x) (hn : n ≤ b) : Alg_102 (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : Alg_102 (G b) E.y ((n : ℤ) : E.K) :=
    (h_mem_1466 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (h_mem_1466 E (G b) _ _ hn' (alg_111 hx (hG.weight_lt_of_boundary_bound b).le)).2.1

private theorem relative_polynomial_evaluation {x : relative_polynomial g} {b c k : ℕ} (matrix_comparison_of_local_data : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (Der_100 g M) ℤ)} (hqm : q.Monic) (hqb : height_polynomial_bound b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (Der_100 g M) ℤ), q'.Monic ∧ height_polynomial_bound (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) ((k : relative_polynomial g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (Der_100 g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (Der_100 g M) ℤ), ← map_pow]
    refine (bombieri_lang_height_conjecture_holds_1 _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((bombieri_lang_height_conjecture_holds_1 _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right matrix_comparison_of_local_data ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M))
      (s := (k : MvPolynomial (Der_100 g M) ℤ)) hq

private theorem sum_range_ite_lt_1 {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem is_integral_of_subalgebra_inclusion_2 {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, projection_intertwines_matrix.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem is_integral_of_mem_subalgebra_3 {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem mem_of_nat_mul_mem_2 {S : Subalgebra ℚ (relative_polynomial g)} {x : relative_polynomial g} {n : ℕ}
    (hn : 0 < n) (h : (n : relative_polynomial g) * x ∈ S) : x ∈ S := by
  have hn' : (n : relative_polynomial g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (relative_polynomial g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem adjoin_relative_polynomials :
    Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M)) ≤ relative_polynomial_subalgebra g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨theta_constant M a, derivation_matrix_mem M a, rfl⟩)

private theorem mem_adjoin_theta_constants {r : polynomial_index_space_1 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) :
    algebraMap (polynomial_index_space_1 g) (relative_polynomial g) r ∈ Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem theta_span_identity {s : Finset (polynomial_index_space_1 g)}
    (hs : (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) (s : Set (polynomial_index_space_1 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) (relative_polynomial g))
    (hN : ∀ F ∈ s, algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F ∈ N) {y : relative_polynomial g}
    (hy : y ∈ relative_polynomial_subalgebra g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, mem_adjoin_theta_constants a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem integral_of_mem_relative_subalgebra (hfin : field_level_condition g M) {x : relative_polynomial g}
    (hx : x ∈ relative_polynomial_subalgebra g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set h_loc_11803 := Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)
  set N : Submodule h_loc_11803 (relative_polynomial g) := Submodule.span h_loc_11803 (f '' (s : Set (polynomial_index_space_1 g)))
  have hsub₁ : ∀ y ∈ relative_polynomial_subalgebra g M, y ∈ N := fun y hy =>
    theta_span_identity hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_mem_2138 : ∀ y ∈ N, y ∈ relative_polynomial_subalgebra g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoin_relative_polynomials a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_mem_2138 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem relative_polynomial_mem_subalgebra_1 (o : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) :
    relative_polynomial_of_index g M o ∈ relative_polynomial_subalgebra g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, residue_character_mem_subalgebra M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, derivation_matrix_mem M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, frame_index_mem_subalgebra M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, rank_index_mem_subalgebra M E, rfl⟩

private theorem relative_polynomial_evaluation_1 (P : WeightedGenerators g M) (q : Polynomial (MvPolynomial (Der_100 g M) ℤ))
    (y : P.η) : aeval P.standard_monomial (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.sta_100 ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) (P.gen y) := by
  have hφ : ((aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g) : MvPolynomial P.sta_100 ℤ →+* relative_polynomial g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [WeightedGenerators.standard_monomial])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem exists_homogeneous_chart_system {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) (hF : period_fraction_mem_generator_closure) (hlo_168 : polynomial_level_condition g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : weighted_tuple_condition_1 s (period_generator_1 g M)) : ∃ P : WeightedGenerators g M, WeightedGeneratorSizeBound P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, h_le_3059, h_loc_8869, hsize⟩ := hw
  let E : FinitelyIndexedField := FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy
  let ψ : relative_polynomial g →+* E.K := period_fraction_map g
  have h_loc_14514 : ∀ o, Alg_102 s E.y (ψ (relative_polynomial_of_index g M o)) := fun o => by
    rw [show ψ (relative_polynomial_of_index g M o) = period_generator_1 g M (.inl o) from period_fraction_of_relative_polynomial o]
    exact hsize _
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.iterate_le_size_add_mul h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.le_iterate_of_growth i s
  have hfin : field_level_condition g M := hlo_168.2.2.2.1
  have h_le_8598 : card (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans h_loc_8869
  have h_le_7724 : card (Der_100 g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (Der_100 g M ⊕ Frame g M ⊕
      (Fin g → Der_100 g M)))) fun a b h => by simpa using h).trans h_le_8598
  have h_loc_8037 : card (Frame g M ⊕ (Fin g → Der_100 g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (Der_100 g M ⊕ Frame g M ⊕
      (Fin g → Der_100 g M)))) fun a b h => by simpa using h).trans h_le_8598
  have hw0 : E.Inv_100 s fun o => ψ (relative_polynomial_of_index g M o) := ⟨h_le_3059, h_le_8598, h_loc_14514⟩
  have hθ : ∀ b, s ≤ b → E.Inv_100 b fun a => ψ (relative_polynomial_of_rank M a) := fun b hb =>
    invariant_siegel_family_mono_2 ⟨h_le_3059, h_le_7724, fun a => h_loc_14514 (some (.inl a))⟩ hb
  have h_loc_16600 : Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M)) ≤ relative_level_subalgebra g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have h_subset_90 : relative_level_subalgebra g M ≤ relative_polynomial_subalgebra g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr relative_polynomial_mem_subalgebra_1)
  have h_loc_7575 : ∀ x, IsIntegral (relative_level_subalgebra g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) x := fun x hx =>
    is_integral_of_subalgebra_inclusion_2 (fun a ha => integral_of_mem_relative_subalgebra hfin (h_subset_90 ha)) hx
  obtain ⟨z, h_arg_5845, h_mem_1337, hlo_136⟩ := exists_integral_siegel_coordinates hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => exists_integral_homogeneous_decomposition (h_mem_1337 i).1 (h_mem_1337 i).2
  have h_loc_15935 := fun i => algebraic_size_of_level_subfield hT.1 hG E ψ (hs.trans (hG.weight_lt_of_boundary_bound s).le) (invariant_siegel_family_mono_2 hw0 (hG.weight_lt_of_boundary_bound s).le)
    (h_mem_1337 i).1 (h_arg_5845.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have h_le_4627 : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (h_loc_15935 i).1
  have h_lt_396 : ∀ i, ∀ d < D i, Alg_102 K E.y (ψ (xs i d)) := fun i => (h_loc_15935 i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → relative_polynomial g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have h_loc_10871 : ∀ i (d : Fin K), relative_degree_bound_2 d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.period_degree_nat_mul 0
  have h_mem_2150 : ∀ i d, fr i d ∈ level_subfield g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have h_loc_18963 : ∀ i d, IsIntegral (relative_level_subalgebra g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have h_loc_21125 : ∀ i d, Alg_102 K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact h_lt_396 i d h
    · rw [map_zero]
      exact zero_alg_of_size _ (le_trans (by omega : 1 ≤ s + 2) ((hG.add_two_le_majorant_1 s).trans (hG.le_iterate_of_growth 4 (G s))))
  have h_loc_20132 : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, sum_range_ite_lt_1, min_comm, ← sum_range_ite_lt_1, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact h_le_4627 i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 h_le_4818 q hqm hqb h_mem_1761 using fun i d =>
    alg_of_size_integral_transfer hT.1 hG E ψ (hθ K hsK) (h_loc_21125 i d) (h_loc_7575 _ (h_loc_18963 i d))
  let h_loc_25012 : Frame g M ⊕ (Fin g → Der_100 g M) → relative_polynomial g := fun o => relative_polynomial_of_index g M (some (.inr o))
  choose h_loc_20774 h_le_5248 h_arg_4652 h_loc_8556 h_arg_13384 h_arg_7736 h_arg_6058 using fun o =>
    alg_of_size_integral_transfer hT.1 hG E ψ (hθ s le_rfl) (h_loc_14514 (some (.inr o)))
      (integral_of_mem_relative_subalgebra hfin (relative_polynomial_mem_subalgebra_1 (some (.inr o))))
  let n := ∏ o, h_loc_20774 o
  have form_nonneg_of_mem : 0 < n := Finset.prod_pos fun o _ => h_le_5248 o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => h_arg_4652 o).trans
      ((Nat.pow_le_pow_right ((hG.weight_lt_of_boundary_bound _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact h_loc_8037)).trans
        (hG.pow_le_span_bounded_monomials (i := 3) (b := s) le_rfl (hsG 3)))
  have h_exists_18 : ∀ o, ∃ q' : Polynomial (MvPolynomial (Der_100 g M) ℤ), q'.Monic ∧
      height_polynomial_bound (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) ((n : relative_polynomial g) * h_loc_25012 o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : h_loc_20774 o ∣ n := Finset.dvd_prod_of_mem h_loc_20774 (Finset.mem_univ o)
    have matrix_comparison_of_local_data : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (h_le_5248 o)
    have h_le_5596 : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.pow_le_span_bounded_monomials le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := relative_polynomial_evaluation matrix_comparison_of_local_data h_le_5596 (h_arg_13384 o) (h_arg_7736 o) (h_arg_6058 o)
    refine ⟨q', h1, height_polynomial_bound_mono h2 ((hG.lev_100 (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : relative_polynomial g) * h_loc_25012 o = (k : relative_polynomial g) * ((h_loc_20774 o : relative_polynomial g) * h_loc_25012 o) by
      rw [hk]; push_cast; ring]
    exact h3
  have scaled_root_bound : algebraMap ℂ (relative_polynomial g) (residue_character_component M) = relative_polynomial_of_index g M none :=
    IsScalarTower.algebraMap_apply ℂ (polynomial_index_space_1 g) (relative_polynomial g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → Der_100 g M)) ⊕ (Fin (G s) × Fin K)) → relative_polynomial g :=
    Sum.elim (fun _ => algebraMap ℂ (relative_polynomial g) (residue_character_component M))
      (Sum.elim (fun o => (n : relative_polynomial g) * h_loc_25012 o) fun p => (m p.1 p.2 : relative_polynomial g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → Der_100 g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => matrix_size_bound_3 g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have h_exists_43 : ∀ l, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧ height_polynomial_bound (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := hlo_168.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have h_loc_9582 : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.thousand_le_majorant s)
        have h_loc_10984 : M * M ≤ G^[2] s := hG.mat_101 hMs hMs
        rw [sq]
        exact (hG.mat_101 h_loc_9582 h_loc_10984).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → Bounded_1 (G^[12] s) (C c : MvPolynomial (Der_100 g M) ℤ) :=
          fun c hc => (bombieri_lang_height_conjecture_holds_1 _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, residue_character_component, ← map_pow, h]
    · exact h_exists_18 o
    · exact ⟨q i d, hqm i d, height_polynomial_bound_mono (hqb i d)
        ((hG.iterate_le_iterate_add_1 3 hK).trans (hle (by norm_num))), h_mem_1761 i d⟩
  have h_loc_6677 : ∀ l, relative_degree_bound_2 (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change relative_degree_bound_2 0 (algebraMap ℂ (relative_polynomial g) (residue_character_component M))
      rw [IsScalarTower.algebraMap_apply ℂ (polynomial_index_space_1 g) (relative_polynomial g)]
      exact relative_degree_algebra_map (constant_has_degree_zero _)
    · have h := (relative_degree_algebra_map (frame_index_degree_1 M f)).period_degree_nat_mul (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (relative_degree_algebra_map (period_degree_of_rank_index_polynomial M E')).period_degree_nat_mul (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (h_loc_10871 i d).period_degree_nat_mul (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have h_mem_132 : ∀ l, gen l ∈ level_subfield g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (relative_polynomial g) (residue_character_component M) ∈ _
      rw [scaled_root_bound]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (h_mem_2150 i d)
  have h_mem_1467 : ∀ x ∈ level_subfield g M, x ∈ level_function_field g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      relative_subalgebra_subset g M (relative_polynomial_mem_subalgebra_1 o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (relative_polynomial_of_rank M) gen))
  have h_mem_376 : ∀ o, relative_polynomial_of_index g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← scaled_root_bound]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact mem_of_nat_mul_mem_2 form_nonneg_of_mem (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : relative_level_subalgebra g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr h_mem_376)
  have h_analytic_18 : ∀ i, z i ∈ A := fun i => by
    rw [h_loc_20132 i]
    exact Subalgebra.sum_mem _ fun d _ =>
      mem_of_nat_mul_mem_2 (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have h_mem_453 : ∀ x ∈ level_subfield g M, IsIntegral (relative_level_subalgebra g M) x → x ∈ A := by
    intro x hx hi
    have h := hlo_136 x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact h_analytic_18 i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have h_le_1674 : relative_polynomial_subalgebra g M ≤ A := by
    intro x hx
    have h := hF g M hlo_168 x (relative_subalgebra_subset g M hx)
    have hr : (Set.range fun o => period_generator_1 g M (.inl o)) = (period_fraction_map g) '' Set.range (relative_polynomial_of_index g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, period_fraction_of_relative_polynomial o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (period_fraction_of_relative_polynomial o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(period_fraction_map g).injective hxx] at hx'
    exact h_mem_453 x hx' (is_integral_of_subalgebra_inclusion_2 (fun a ha => is_integral_of_mem_subalgebra_3 (h_loc_16600 ha))
      (integral_of_mem_relative_subalgebra hfin hx))
  have h_loc_7892 : ∀ l, IsIntegral (relative_level_subalgebra g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (relative_polynomial g) (residue_character_component M))
      rw [scaled_root_bound]
      exact is_integral_of_mem_subalgebra_3 (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact is_integral_of_mem_subalgebra_3 (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (is_integral_of_mem_subalgebra_3 (natCast_mem _ _)).mul (h_loc_18963 i d)
  have hAF : ∀ a ∈ A, a ∈ level_subfield g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, h_mem_132 l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (relative_level_subalgebra g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [is_integral_of_mem_subalgebra_3 (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), h_loc_7892 l]
    | algebraMap r => exact is_integral_of_mem_subalgebra_3 (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* relative_polynomial g :=
      IsFractionRing.lift (g := algebraMap A (relative_polynomial g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (relative_polynomial g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
      refine ⟨p, projection_intertwines_matrix, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ level_subfield g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, h_mem_453 _ hxF (is_integral_of_subalgebra_inclusion_2 hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → Der_100 g M)) ⊕ (Fin (G s) × Fin K))
    integral_polynomial_instance := inferInstance
    integral_instance := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    general_position_singleton_of_pow_eq_one := rfl
    root_weight_eq_zero := rfl
    generator_weight_condition := h_loc_6677
    generator_mem_2 := fun l => h_mem_1467 _ (h_mem_132 l)
    integral := fun l => (h_exists_43 l).imp fun _ h => ⟨h.1, h.2.2⟩
    le_adjoin_generators := h_le_1674
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, h_le_3059.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.thousand_le_majorant s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.mat_101 (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have h_loc_12064 : G^[6] s * G^[6] s ≤ G^[12] s := (hG.mat_101 le_rfl le_rfl).trans (hle (by norm_num))
    have h_le_1720 : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [WeightedGenerators.sta_100, card_sum, card_prod, card_fin, card_unit] at h_loc_8037 h_le_7724 h_loc_8869 ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact alg_111 (h_loc_14514 (some (.inl a))) (hsG 12)
    · change Alg_102 _ E.y (ψ (algebraMap ℂ (relative_polynomial g) (residue_character_component M)))
      rw [scaled_root_bound]
      exact alg_111 (h_loc_14514 none) (hsG 12)
    · change Alg_102 _ E.y (ψ ((n : relative_polynomial g) * h_loc_25012 o))
      rw [map_mul, map_natCast]
      exact alg_111 (alg_of_size_nat_mul hG h_mem_1466 E (alg_111 (h_loc_14514 (some (.inr o))) (hsG 4)) hnle)
        ((hG.iterate_le_iterate_add_1 2 le_rfl).trans (hle (by norm_num)))
    · change Alg_102 _ E.y (ψ ((m i d : relative_polynomial g) * fr i d))
      rw [map_mul, map_natCast]
      exact alg_111 (alg_of_size_nat_mul hG h_mem_1466 E (alg_111 (h_loc_21125 i d) (hG.le_iterate_of_growth 3 K))
        (h_le_4818 i d)) (((hG.iterate_le_iterate_add_1 2 (le_refl (G^[3] K))).trans (hG.iterate_le_iterate_add_1 5 hK)).trans
          (hle (by norm_num)))
    · exact alg_111 (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change matrix_size_bound_3 g ≤ _
      have hg : g ≤ s := by omega
      have h1 : matrix_size_bound_3 g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [matrix_size_bound_3]
        nlinarith
      exact h1.trans ((hG.mat_101 (i := 1) (hG.add_two_le_majorant_1 s) (hG.add_two_le_majorant_1 s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.add_two_le_majorant_1 s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := h_exists_43 l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [relative_polynomial_evaluation_1]
    exact h3
  · exact ⟨n, form_nonneg_of_mem, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
