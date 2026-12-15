import P.TendstoOfFlatValuationTransfer_M92316
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_3.finite_place_chordal_distance_properties
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal RationalUltrascale Matrix
noncomputable section
variable {σ : RationalUltrascale} {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q]

theorem exists_siegel_derivation_family (Φ : Inv_100 ℚ Ω) {a : Ω} (ha : ¬ IsAlgebraic ℚ a) {L ι : Type} [Field L] [CharZero L] [Algebra Ω L] [Finite ι]
    (z : ι → L) (alg : Algebra.IsAlgebraic (adjoin Ω (Set.range z)) L) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Derivation ℚ L L) (y : Fin (n + 1) → L), SeparatingLiftFamily ℚ D y ∧ ∀ i, y i ∈ adjoin Ω (Set.range z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range (algebraMap Ω L ∘ Φ.b) ∪ Set.range z := ⟨_, rfl⟩
  have s1 : ∀ a ∈ S, a ∈ (adjoin ℚ S).toSubfield := fun a h => subset_adjoin ℚ S h
  have s2 : ∀ c, c ∈ (adjoin ℚ S).toSubfield.comap (algebraMap Ω L) := fun c => exists_finset_valuation_bound_of_mem_adjoin (Ω := ℚ) (s := Set.range Φ.b) _
    (fun q => SubfieldClass.ratCast_mem _ q) (Set.forall_mem_range.2 fun i => s1 _ (hS.ge (Or.inl ⟨i, rfl⟩))) (Φ.top.ge mem_top)
  have le : (adjoin Ω (Set.range z)).toSubfield ≤ (adjoin ℚ S).toSubfield := fun c hc =>
    exists_finset_valuation_bound_of_mem_adjoin (Ω := Ω) (s := Set.range z) (adjoin ℚ S).toSubfield s2 (fun c h => s1 _ (hS.ge (Or.inr h))) hc
  obtain ⟨n, y, tb, hy⟩ := exists_finite_transcendence_basis_subset (K := ℚ) (s := S) (((Set.finite_range _).union (Set.finite_range z)).subset hS.le)
    ⟨fun c => (alg.isAlgebraic c).ringHom_of_comp_eq (S := adjoin ℚ S)
      (Subfield.inclusion le) (RingHom.id L) (RingHom.injective _) rfl⟩
  cases n with
  | zero =>
    exact (ha ((isAlgebraic_algHom_iff (algebraMap Ω L).toRatAlgHom (algebraMap Ω L).injective).1
      ((tb.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic _))).elim
  | succ n =>
    choose D hD using fun a => weighted_submodule_valuation_condition tb fun b => if a = b then 1 else 0
    refine ⟨n, D, y, ⟨tb, hD⟩, fun i => ?_⟩
    obtain ⟨j, h⟩ | h := hS.le (hy i)
    · rw [← h]; exact IntermediateField.algebraMap_mem _ (Φ.b j)
    · exact subset_adjoin _ _ h

abbrev wt (Φ : Inv_100 ℚ Ω) {L : Type} [Field L] [Algebra Ω L] {l m : ℕ} (b : Fin l → Ω) (c w ν : ℕ) (z : Fin m → Fin (Φ.M + 1) → L)
    (O : ValuationSubring L) : O.ValueGroup :=
  max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply Φ.F)^[ν] (z i)) ^ w
theorem siegel_derivation_continuity (loc : signed_level_compact_cover_criterion) (Φ : Inv_100 ℚ Ω) {L τ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Ω L] [Fintype τ] {l m n : ℕ}
    (b : Fin l → Ω) (c w ν : ℕ) {z : Fin m → Fin (Φ.M + 1) → L} {D : Fin (n + 1) → Derivation ℚ L L} {y : Fin (n + 1) → L}
    (scalar_tower_polynomial_comparison : SeparatingLiftFamily ℚ D y) (E : IntermediateField Ω L) (hy : ∀ i, y i ∈ E) (h_le_963 : ∀ i j, z i j ∈ E) (zero_mem_ideal : ∀ i, Φ.I ≤ eval_eq_zero_of_mapped_theta_vanishing Ω (z i))
    (z0 : ∀ i ν, (cont_diff_at_complex_linear_apply Φ.F)^[ν] (z i) ≠ 0) (g : τ → L) (pow_mul_pow_mem : ∀ J, g J ∈ E) (hg : ∀ J, EquivariantDomainMap D (g J) (Φ.δ ^ ν) (wt Φ b c w ν z)) :
    ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, eval_coordinate_pair D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) →
      ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ sup_coordinate_valuation O g ^ Φ.δ ^ ν ≤ O.valuation (eval_coordinate_pair D u) ^ Φ.δ ^ ν *
        (wt Φ b c w ν z O * max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ Fin.append Φ.b b)) ^ Φ.δ ^ ν) := by
  obtain ⟨l₁, s, s0, affine_product_remainder_le, hs⟩ : descends_to_subfield E (wt Φ b c w ν z) :=
    ((descends_to_subfield.opt (a := algebraMap Ω L ∘ b) fun i => E.algebraMap_mem (b i)).pow (c * Φ.δ ^ ν)).mul
      (descends_to_subfield.witt_filtration_finset_prod (fun i => (descends_to_subfield.reindex_bounded_family (z0 i ν) (iterate_coordinates_mem_subfield E Φ.F ν (h_le_963 i))).pow w) Finset.univ)
  obtain ⟨l₂, s', -, h_loc_10849, hs'⟩ := descends_to_subfield.witt_filtration_finset_prod (fun i => (descends_to_subfield.reindex_bounded_family (a := z i) (z0 i 0) (h_le_963 i)).pow w) Finset.univ
  obtain ⟨U, hU, hO⟩ := loc ℚ L n D y scalar_tower_polynomial_comparison (E.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q) (Φ.δ ^ ν) _ _ _ _
    (g ∘ (Fintype.equivFin τ).symm) s s' (algebraMap Ω L ∘ Fin.append Φ.b b) hy (fun i => pow_mul_pow_mem ((Fintype.equivFin τ).symm i)) affine_product_remainder_le h_loc_10849
    (fun i => E.algebraMap_mem (Fin.append Φ.b b i)) (pow_pos (two_pos.trans_le Φ.two) ν) s0
    (fun i O u h => (hg ((Fintype.equivFin τ).symm i) O u h).trans_eq (congrArg _ (hs O).symm)) fun O h1 h2 => by
      have h3 : sup_coordinate_valuation O (algebraMap Ω L ∘ b) ≤ 1 :=
        Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (by simpa using h2 (Fin.natAdd _ i))
      simp only [hs, hs', wt]
      rw [max_eq_left h3, one_pow, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by
        rw [siegel_coordinate_integrality Φ O (fun q => by simpa using h1 q) (fun i => by simpa using h2 (Fin.castAdd _ i)) ν _ (zero_mem_ideal i),
          pow_right_comm]
  exact ⟨U, hU, fun O h => by simpa only [hs, sup_coordinate_valuation_equiv] using hO O h⟩
theorem push (Φ : Inv_100 ℚ Ω) {L Q τ : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] [Fintype τ] {l l' m : ℕ}
    (e : L →ₐ[Ω] Q) (b : Fin l → Ω) (b' : Fin l' → Ω) (c w ν A : ℕ) (z : Fin m → Fin (Φ.M + 1) → L) (η j : L) (v : τ → L)
    (O : ValuationSubring Q) {O' : ValuationSubring L} (hO : O' = O.comap e.toRingHom)
    (h : sup_coordinate_valuation O' (η • v) ^ A ≤ O'.valuation j ^ A * (wt Φ b c w ν z O' * max 1 (sup_coordinate_valuation O' (algebraMap Ω L ∘ b')) ^ A)) :
    (∀ u, O'.valuation u = 1 → O.valuation (e u) = 1) ∧ O.valuation (e η ^ A) * sup_coordinate_valuation O (e ∘ v) ^ A ≤ O.valuation (e j) ^ A *
      (wt Φ b c w ν (fun i => e ∘ z i) O * max 1 (sup_coordinate_valuation O (algebraMap Ω Q ∘ b')) ^ A) := by
  subst hO
  obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := exists_monotone_comap_value_group_map e.toRingHom O
  have antilinear_part_eq : ∀ {ι : Type} (b : ι → Ω), e.toRingHom ∘ algebraMap Ω L ∘ b = algebraMap Ω Q ∘ b := fun b =>
    _root_.funext fun i => e.commutes _
  refine ⟨fun u hu => (h_mem_2215 u).symm.trans (by rw [hu, map_one]), ?_⟩
  replace h := h_loc_3617 h
  rw [sup_coordinate_valuation_smul] at h
  simp only [wt, map_pow, map_mul, map_prod, h_loc_3617.map_max, map_one, h_mem_2215, map_sup_coordinate_valuation h_loc_3617 h_mem_2215, antilinear_part_eq] at h
  rw [map_pow, ← mul_pow]
  simp only [wt, ← embedding_iterate_eval]
  exact h
theorem bounded_representation_of_valuation_tests {B κ τ : Type} [Fintype B] [Fintype κ] [Fintype τ] {j : B → σ.Q} {u : B → κ → σ.Q} (fb : σ.valuation_family_bound j u 0)
    (v : τ → σ.Q) {g : σ.Q} (symmetric_shear_conjugation : g ≠ 0) (A : ℕ) {f c} (hb : ValuedPolynomial_5.ContainsSpecialLinear_1.has_bounded_valuation_representation σ f c) (key : ∀ O : ValuationSubring σ.Q, Over base_field O →
      ∃ β, (∀ i, O.valuation (u β i) = 1) ∧ O.valuation g * sup_coordinate_valuation O v ^ A ≤ O.valuation (j β) ^ A * f O) : A * σ.recursive_weight_bound v ≤ c := by
  rcases eq_or_ne v 0 with rfl | v0
  · exact ((congrArg _ (σ.recursive_weight_const_eq_zero 0)).trans (mul_zero _)).trans_le zero_le
  obtain ⟨_, _, v', v1, v2, -⟩ := σ.affine_height_scaling v A
  obtain ⟨_, _, t, -, t1, t2⟩ := hb
  simp only [← v1, ← t1] at key
  have m1 := σ.valuation_cover_criterion t (v2 v0) fb A 0 1 symmetric_shear_conjugation ∅ ∅ (fun O h => (key O h).imp fun _ h => by rw [pow_one]; exact h.2)
    (fun q _ => (key _ (σ.quotient_valuation_subring_over_base q)).imp fun _ h => ⟨h.1, by rw [pow_one]; exact h.2⟩) fun _ h => h.elim
  have dot_product_singleton_words := σ.weight_le_of_valuation_le v v' v0 A 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, v1]
  simp only [σ.matrix_sequence_empty, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 dot_product_singleton_words
  exact dot_product_singleton_words.trans (m1.trans t2)
theorem app_100 {A m c w W : ℕ} {x β₁ β₂ H : ℝ≥0∞} (exists_preimage_of_mem_degree_zero : 0 < A) (h1 : m ≤ A) (h2 : w ≤ W)
    (h : A * x ≤ (c * A : ℕ) * β₁ + m * (w * H) + A * β₂) : x ≤ c * β₁ + W * H + β₂ := by
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 exists_preimage_of_mem_degree_zero.ne') (natCast_ne_top _)).1 (h.trans ?_)
  rw [mul_add, mul_add, Nat.cast_mul, mul_comm (c : ℝ≥0∞) A, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 h1) (mul_le_mul' (Nat.cast_le.2 h2) le_rfl))) le_rfl
omit [CharZero Ω] in
theorem coordinate_evaluation_subfield_criterion {L Q : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] (e : L →ₐ[Ω] Q) {M m r : ℕ} (P : Fin r → OrthogonalTripotentDecomposition M Ω)
    (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (z : Fin m → Fin (M + 1) → L) (T : Subfield Q)
    (h1 : ∀ a, algebraMap Ω Q a ∈ T) (h2 : ∀ i j, e (z i j) ∈ T) :
    (C.map (algebraMap Ω Q) *ᵥ exists_ring_model_of_product_independence P fun i => e ∘ z i) = e ∘ (C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence P z) ∧
      (∀ J, (C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence P z) J ∈ adjoin Ω (Set.range z.uncurry)) ∧
      ∀ a ∈ adjoin Ω (Set.range z.uncurry), e a ∈ T := by
  refine ⟨_root_.funext fun J => ?_, fun J => sum_mem fun K _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => aeval_mem_of_integral_coeffs _ (z := z i) (fun j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) _), fun a h => exists_finset_valuation_bound_of_mem_adjoin (T.comap e.toRingHom)
      (fun c => by simpa using h1 c) (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j) h⟩
  simp only [Function.comp_apply, mulVec, dotProduct, exists_ring_model_of_product_independence, map_sum, map_mul, map_prod, aeval_homogenization, Matrix.map_apply,
    AlgHom.commutes]
theorem exists_transcendental_element_1 (Φ : Inv_100 ℚ Ω) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.recursive_weight_bound (algebraMap Ω σ.Q ∘ y₀) ≠ 0) :
    ∃ a : Ω, ¬ IsAlgebraic ℚ a := not_forall.1 fun h => h₀ (recursive_weight_eq_zero_of_rational fun p =>
  (IntermediateField.mem_bot.1 (Φ.reg (y₀ p) (h _))).imp fun q e =>
    (congrArg (algebraMap Ω σ.Q) e).symm.trans (map_ratCast (algebraMap Ω σ.Q) q))

theorem exists_quartic_duplication_matrix (subspace_discrepancy : extension_submodule_1) (loc : signed_level_compact_cover_criterion) (valued_matrix_criterion_1 : affine_relation_valuation_condition) (Φ : Inv_100 ℚ Ω) (T : Subfield σ.Q) (hT : ∀ a ∈ T, ArithmeticProjectorData a ∧ σ.recursive_weight_bound ![1, a] ≠ ⊤)
    (h_mem_2487 : ∀ a, algebraMap Ω σ.Q a ∈ T) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.recursive_weight_bound (algebraMap Ω σ.Q ∘ y₀) ≠ 0)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) :
    ∃ (A : SplitLieQuotient Φ.I) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
      C.det ≠ 0 ∧ ∀ x : Fin m → Fin (Φ.M + 1) → σ.Q, (∀ i j, x i j ∈ T) →
        (∀ i ν, (cont_diff_at_complex_linear_apply Φ.F)^[ν] (x i) ≠ 0 ∧ σ.recursive_weight_bound ((cont_diff_at_complex_linear_apply Φ.F)^[ν] (x i)) ≤ H) → compatible_level_coordinates Φ.I Φ.κ x → σ.recursive_weight_bound (C *ᵥ exists_ring_model_of_product_independence (A.P a) x) ≤ C₀ := by
  obtain ⟨A, l, c, b, w, hA⟩ := valued_matrix_criterion_1 Ω Φ
  obtain ⟨a₀, h₀⟩ := exists_transcendental_element_1 Φ y₀ h₀
  have k : ∀ {l : ℕ} (b : Fin l → Ω), ∃ β ≠ ⊤, ValuedPolynomial_5.ContainsSpecialLinear_1.has_bounded_valuation_representation σ (fun O => max 1 (sup_coordinate_valuation O (algebraMap Ω σ.Q ∘ b))) β := fun b =>
    ⟨_, σ.recursive_weight_ne_top_of_pair (algebraMap Ω σ.Q ∘ b) fun j => (hT _ (h_mem_2487 (b j))).2, recursive_weight_adjoin_one _⟩
  obtain ⟨β₁, f1, shifted_commutator_sandwich_eq_zero⟩ := k b
  obtain ⟨β₂, f2, mul_106⟩ := k (Fin.append Φ.b b)
  refine ⟨A, c * β₁ + (∑ a, w a : ℕ) * H + β₂, add_ne_top.2 ⟨add_ne_top.2 ⟨mul_ne_top (natCast_ne_top _) f1,
    mul_ne_top (natCast_ne_top _) hH⟩, f2⟩, fun a m => ?_⟩
  obtain ⟨C, hC, hN⟩ := hA a m m
  clear hA
  refine ⟨C.map (algebraMap Ω σ.Q), by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero], fun x hx hg hi => ?_⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ i, ValuedPolynomial_5.ContainsSpecialLinear_1.has_bounded_valuation_representation σ (sup_coordinate_valuation · ((cont_diff_at_complex_linear_apply Φ.F)^[m] (x i))) H := fun i =>
    ⟨_, inferInstance, _, (hg i m).1, fun _ => rfl, (hg i m).2⟩
  have scaled_product_le_scaled_sq := ((shifted_commutator_sandwich_eq_zero.pow (c * Φ.δ ^ m)).mul (ValuedPolynomial_5.ContainsSpecialLinear_1.has_bounded_valuation_representation.witt_filtration_finset_prod fun i => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i).pow (w a))).mul (mul_106.pow (Φ.δ ^ m))
  obtain ⟨L, _, _, _, e, z', hz, alg⟩ := exists_common_galois_extension (K := Ω) x.uncurry
  obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin (Φ.M + 1) → L, z' = z.uncurry := ⟨Function.curry z', rfl⟩
  obtain rfl : x = fun i => e ∘ z i := funext₂ fun i j => (hz (i, j)).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  obtain ⟨n, D, y, scalar_tower_polynomial_comparison, hy⟩ := exists_siegel_derivation_family Φ h₀ _ alg
  replace hi := algebraic_independence_of_dense_image e hi
  obtain ⟨η, h_le_2666, eta_pos, hη⟩ := hN L n D y z scalar_tower_polynomial_comparison hi hy
  clear hN
  obtain ⟨ev, prime_power_residue_family, eT⟩ := coordinate_evaluation_subfield_criterion e (A.P a) C z T h_mem_2487 hx
  rw [ev]
  generalize C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence (A.P a) z = v at hη prime_power_residue_family
  obtain ⟨U, hU, hO⟩ := siegel_derivation_continuity loc Φ b c (w a) m (z := z) scalar_tower_polynomial_comparison _ hy
    (fun i j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) (fun i => (hi.1 i).1)
    (fun i ν h => (hg i ν).1 ((embedding_iterate_eval e Φ.F ν (z i)).symm.trans (by rw [h]; exact _root_.funext fun _ => map_zero e)))
    (η • v) (fun J => mul_mem h_le_2666 (prime_power_residue_family J)) hη
  have fb := subspace_discrepancy σ T hT L e.toRingHom _ D y U scalar_tower_polynomial_comparison (fun i => eT _ (hy i)) fun u hu => ⟨(hU u hu).1, fun i => eT _ ((hU u hu).2 i)⟩
  refine app_100 (pow_pos (two_pos.trans_le Φ.two) m) ((Fintype.card_fin m).trans_le (Nat.lt_pow_self Φ.two).le)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (bounded_representation_of_valuation_tests fb _ (pow_ne_zero (Φ.δ ^ m) ((map_ne_zero e).2 eta_pos)) _ scaled_product_le_scaled_sq fun O h => ?_)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hO (O.comap e.toRingHom) fun q =>
    ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact map_rat_mem_of_inv_nat_mem h q)
  obtain ⟨p1, p2⟩ := push Φ e b _ c (w a) m _ z η _ v O rfl triple_sub_one_mul_eq_zero
  exact ⟨⟨u, u1⟩, fun i => p1 _ (mem_subfield_of_algebraic_sequence i), p2⟩

section
variable {k Q ι : Type} [Field k] [Field Q] [Algebra k Q] {M : ℕ}
theorem bounded_generated_family_transfer [IsAlgClosed Q] (E : IntermediateField k Q) {I : Ideal (OrthogonalTripotentDecomposition M Q)} {F : Fin (M + 1) → OrthogonalTripotentDecomposition M Q} (transfer_definable_iff_from_distinguished_model : HasBoundedRelationComplexity E I F)
    (pr : I.IsPrime) (hom : Hom I) {δ t : ℕ} (induced_element_map : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ I, bind₁ F P ∈ I)
    (G : Fin (M + 1) → Fin (M + 1) → OrthogonalTripotentDecomposition M Q) (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧
      ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E) {J : Ideal (OrthogonalTripotentDecomposition M E)}
    (blo_104 : J = I.comap (MvPolynomial.map (algebraMap E Q))) : ∃ (F' : Fin (M + 1) → OrthogonalTripotentDecomposition M E) (G' : Fin (M + 1) → Fin (M + 1) → OrthogonalTripotentDecomposition M E),
      Hom J ∧ (∀ (L : Type) [Field L] [Algebra E L], (J.map (MvPolynomial.map (algebraMap E L))).IsPrime) ∧
      Algebra.trdeg E (OrthogonalTripotentDecomposition M E ⧸ J) = Algebra.trdeg Q (OrthogonalTripotentDecomposition M Q ⧸ I) ∧ (∀ j, (F' j).IsHomogeneous δ) ∧ (∀ P ∈ J, bind₁ F' P ∈ J) ∧
      cont_diff_at_complex_linear_apply (L := Q) F' = cont_diff_at_complex_linear_apply F ∧ (∀ i j, (G' i j).IsHomogeneous t) ∧ ∀ i, X i ^ (t + δ) - ∑ j, G' i j * F' j ∈ J := by
  choose F' hF using fun j => exists_common_number_field (K := E) (F j) fun α => ⟨⟨_, transfer_definable_iff_from_distinguished_model.1 j α⟩, rfl⟩
  choose G' hG' using fun i j => exists_common_number_field (K := E) (G i j) fun α => ⟨⟨_, ((hG i).2 j).2 α⟩, rfl⟩
  have hh : ∀ {P : OrthogonalTripotentDecomposition M E} {P' m}, MvPolynomial.map (algebraMap E Q) P = P' → P'.IsHomogeneous m → P.IsHomogeneous m :=
    fun e h => IsHomogeneous.of_map (algebraMap E Q).injective (by rw [e]; exact h)
  have d2 : J.map (MvPolynomial.map (algebraMap E Q)) = I := by rw [blo_104]; exact transfer_definable_iff_from_distinguished_model.2
  have h_mem_952 : ∀ P, P ∈ J ↔ MvPolynomial.map (algebraMap E Q) P ∈ I := fun P => by rw [blo_104, Ideal.mem_comap]
  have p2 : (J.map (MvPolynomial.map (algebraMap E Q))).IsPrime := by rw [d2]; exact pr
  refine ⟨F', G', fun P hP m => ?_, fun L _ _ => exists_iterate_stable_prime_subset J p2, (trdeg_quotient_base_change J p2).trans (by rw [d2]), fun j => hh (hF j) (induced_element_map j),
    fun P hP => ?_, funext₂ fun x j => ?_, fun i j => hh (hG' i j) ((hG i).2 j).1, fun i => ?_⟩
  · have e : MvPolynomial.map (algebraMap E Q) (homogeneousComponent m P) =
        homogeneousComponent m (MvPolynomial.map (algebraMap E Q) P) := MvPolynomial.ext _ _ fun α => by
      simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp
    rw [h_mem_952, e]; exact hom _ ((h_mem_952 P).1 hP) m
  · rw [h_mem_952, map_bind₁, _root_.funext hF]; exact maps _ ((h_mem_952 P).1 hP)
  · change aeval x (F' j) = aeval x (F j)
    rw [← hF, aeval_map_algebraMap]
  · simpa only [h_mem_952, map_sub, map_pow, map_X, map_sum, map_mul, hF, hG'] using (hG i).1
theorem exists_finite_bihomogeneous_relations [Algebra ℚ Q] (y : ι → Q) (T : Subfield Q) (h : ∀ i, y i ∈ T) : ∃ y' : ι → adjoin ℚ (Set.range y),
    algebraMap _ Q ∘ y' = y ∧ (∀ a, a ∈ Subfield.closure (Set.range y')) ∧ ∀ a : adjoin ℚ (Set.range y), algebraMap _ Q a ∈ T := by
  let y' : ι → adjoin ℚ (Set.range y) := fun p => ⟨y p, subset_adjoin _ _ ⟨p, rfl⟩⟩
  refine ⟨y', rfl, fun a => ?_, fun a => exists_finset_valuation_bound_of_mem_adjoin T (fun q => by simp) (Set.forall_mem_range.2 h) a.2⟩
  obtain ⟨a', h1, h2⟩ := exists_finset_valuation_bound_of_mem_adjoin (Ω := ℚ) (s := Set.range y) (a := a.1) ((Subfield.closure (Set.range y')).map (algebraMap _ Q))
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    (by rintro _ ⟨p, rfl⟩; exact ⟨y' p, Subfield.subset_closure ⟨p, rfl⟩, rfl⟩) a.2
  rwa [← show a' = a from Subtype.ext h2]
end
theorem theta_bound_of_reduced_periods (D : ModularDivisibilityData σ) (hom : ∀ j, (D.F j).IsHomogeneous D.δ) {H : ℝ≥0∞}
    (hb : ∀ x : Fin (D.M + 1) → σ.Q, x ∈ D.P → σ.recursive_weight_bound x ≤ H) (ν : ℕ) {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) :
    (cont_diff_at_complex_linear_apply D.F)^[ν] x ≠ 0 ∧ σ.recursive_weight_bound ((cont_diff_at_complex_linear_apply D.F)^[ν] x) ≤ H := by
  obtain ⟨c, hc⟩ : ∃ c : σ.Q, c • (cont_diff_at_complex_linear_apply D.F)^[ν] x ∈ D.P := by
    induction ν with
    | zero => exact ⟨1, by rw [one_smul]; exact hx⟩
    | succ ν ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', h⟩ := D.trace_span_of_paired_scalars _ hc
      rw [eval_homogeneous_smul hom, smul_smul, ← Function.iterate_succ_apply' (cont_diff_at_complex_linear_apply D.F)] at h
      exact ⟨_, h⟩
  exact ⟨right_ne_zero_of_smul hc.1, (σ.torsion_update_identity _ (left_ne_zero_of_smul hc.1)).ge.trans (hb _ hc)⟩

theorem symplectic_action_chordal_properties : chordal_properties_of_symplectic_action := by
  intro iterated_ratio_analytic_criterion hb subspace_discrepancy loc valued_matrix_criterion_1 σ D
  obtain ⟨T, hT⟩ := witt_lift_exp_compatibility σ
  obtain ⟨H, hH, hb⟩ := hb σ D
  obtain ⟨-, hom, cert⟩ := iterated_ratio_analytic_criterion σ D.toFermionicVacuumRelations
  obtain ⟨t, G, hG⟩ := cert _ D.transfer_definable_iff_from_distinguished_model
  obtain ⟨F, G', d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, ap, derivation_six_eq_zero, h_loc_23559⟩ := bounded_generated_family_transfer D.E D.transfer_definable_iff_from_distinguished_model D.prime D.hom hom D.maps G hG (J := D.J) rfl
  have complex_cross_ratio : ∀ x ∈ D.P, ∀ i, x i = 1 → ∀ j, x j ∈ T := fun x hx i hi j =>
    (hT _).2 ⟨hx.2.2.1 j, ne_top_of_le_ne_top hH ((recursive_weight_pair_le hi j).trans (hb x hx))⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, cocharacter_continuity_condition⟩ := exists_finite_bihomogeneous_relations D.y.uncurry T fun p => complex_cross_ratio _ (D.mem p.1).1 0 (D.mem p.1).2 p.2
  obtain ⟨s, b, top, cont_diff_and_polynomial_of_linear_generators⟩ := homogeneous_family_degree_criterion (two_pos.trans_le D.two).ne' D.J F G' analytic_complexity_bound derivation_six_eq_zero h_loc_23559 y y2
  obtain ⟨A, C₀, h0, h⟩ := exists_quartic_duplication_matrix subspace_discrepancy loc valued_matrix_criterion_1
    { s := s, M := D.M, κ := D.κ, δ := D.δ, b := b, top := top, reg := fun a => derivation_frame_base_change a ((hT _).1 (cocharacter_continuity_condition a)).1, two := D.two
      pos := D.pos, I := D.J, hom := d1, exists_iterate_stable_prime_subset := d2, dim := d3.trans D.dim, F := F, induced_element_map := analytic_complexity_bound, maps := valuation_bound_of_zero_free_polydisc
      cont_diff_and_polynomial_of_linear_generators := fun L _ _ O x _ => cont_diff_and_polynomial_of_linear_generators L O x } T (fun a => (hT a).1) cocharacter_continuity_condition y (by rw [mixed_anticommutator_eq_scaled_delta, D.one]; exact one_ne_zero) hH
  refine ⟨A, C₀, h0, fun a m => ?_⟩
  obtain ⟨C, h1, h2⟩ := h a m
  refine ⟨C, h1, fun x hx hi => h2 x (fun i => (hi.1 i).2.elim (complex_cross_ratio _ (hx i))) (fun i ν => ?_) hi⟩
  dsimp only
  rw [ap]
  exact theta_bound_of_reduced_periods D.toModularDivisibilityData hom hb ν (hx i)

end
end ValuedFieldExtensions_3.finite_place_chordal_distance_properties
