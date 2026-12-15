import P.ExistsRingHomOfFractionRelations_M76941
import P.SpanMulMono_M07087
import P.AdditionFormulaDerivatives_M36306

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.U.AffineLieDomainMap
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (preserves_tagged_data)
open is_admissible_matrix.galois_equivariant_correspondence_growth (ht DifferentialHeightData)
open ArithmeticMatrix.R (PadicComplexValuation)
open NumberField finite_scale_index.H.ValuedFieldIntegration Height Module Classical
open PolynomialMethods.analytic_descent_1 (WeightedIrreducibilityBounds level_complexity_condition map_bilinear_expression assemble_block_matrix weighted_irreducibility_at_coordinate weighted_irreducibility_zero exists_bounded_common_annihilator le_expanded_bound_of_level_le iterate_bound_add)
open PolynomialMatrix_4 (le_expansion exp_iterate_add bound_mono_right exp_bound_mono)
attribute [local irreducible] PolynomialMatrix_4.E
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ : ℕ}
theorem log_height_aeval_le_5 {κ : Type} [Fintype κ] {f : MvPolynomial κ ℤ} {Y : ℕ} (p : ClosedProjectiveEmbedding f Y (2 ^ Y)) (k : Equ_100) [NumberField k] (u : κ → k) (H : ℝ)
    (d : (finrank ℚ k : ℝ) ≤ H) (h : ∀ c, logHeight₁ (u c) ≤ H) :
    logHeight₁ (aeval u f) ≤ ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) : ℕ) * H := by
  obtain ⟨p1, p2⟩ := SiegelGeometry.scalar_extension_condition_1.level_subgroup.analytic_composition_bound κ f Y _ p
  have H0 := (number_field_finrank_pos.trans_le d).le
  have cont_diff_at_smul_fderiv_apply : ∀ {ι : Type} (x : ι → k) (g : ℝ) (s : Finset ι), (∀ i ∈ s, logHeight₁ (x i) ≤ g) →
      logHeight₁ (∑ i ∈ s, x i) ≤ s.card * (g + H) ∧ logHeight₁ (∏ i ∈ s, x i) ≤ s.card * g := fun x g s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s m ih =>
      intro w
      obtain ⟨ist_101, ite_101⟩ := ih fun i c => w i (Finset.mem_cons_of_mem c)
      have := w a (Finset.mem_cons_self a s)
      rw [Finset.sum_cons, Finset.prod_cons, Finset.card_cons]
      push_cast
      exact ⟨by linarith [log_height_add_le_of_finrank_le d (x a) (∑ i ∈ s, x i)], by linarith [logHeight₁_mul_le (x a) (∏ i ∈ s, x i)]⟩
  have dg : ∀ μ ∈ f.support, ∀ i, μ i ≤ Y := fun μ m i =>
    (MvPolynomial.monomial_le_degreeOf i m).trans ((MvPolynomial.degreeOf_le_totalDegree f i).trans p1)
  have cd : f.support.card ≤ (Y + 1) ^ Fintype.card κ := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (Y + 1))
    (fun μ : κ →₀ ℕ => ⇑μ) (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (dg μ m i)))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (cont_diff_at_smul_fderiv_apply _ (2 * 2 ^ Y * H + Fintype.card κ * (Y * H)) _ fun μ m => (logHeight₁_mul_le _ _).trans (add_le_add ?_
    (cont_diff_at_smul_fderiv_apply _ _ _ fun i _ => ?_).2)).1.trans ?_
  · have a := (cont_diff_at_smul_fderiv_apply (fun _ => 1) H (Finset.range (f.coeff μ).natAbs) fun _ _ => by simpa using H0).1
    have b : ((f.coeff μ).natAbs : ℝ) ≤ 2 ^ Y := by rw [Nat.cast_natAbs, Int.cast_abs]; exact p2 μ
    rw [Finset.sum_const, Finset.card_range, nsmul_one] at a
    have c : logHeight₁ (algebraMap ℤ k (f.coeff μ)) = logHeight₁ ((f.coeff μ).natAbs : k) := by
      rcases Int.natAbs_eq (f.coeff μ) with e | e <;> conv_lhs => rw [e]
      · rw [map_natCast]
      · rw [map_neg, map_natCast, logHeight₁_neg]
    nlinarith
  · rw [logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (dg μ m i)) (h i) (by rw [logHeight₁_eq_logHeight]; exact logHeight_nonneg _) Y.cast_nonneg
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
    push_cast
    ring
theorem exists_uniform_specialization_height_bound {κ : Type} [Fintype κ] {Y : ℕ} {q : Polynomial (MvPolynomial κ ℤ)} (hs : polynomial_valuation_bound_3 q Y) :
    ∃ g ≤ (2 * Y + 1) * ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) + 1), ∀ (k : Equ_100) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (eval_int_mv_polynomial u) b = 0 → logHeight₁ b ≤ g * H := by
  have hq := hs.1
  have hg := fun i => log_height_aeval_le_5 (hs.2.2 i)
  generalize (Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) = G at hg ⊢
  have hG : ∀ i < q.natDegree, G ≤ G := fun _ _ => le_rfl
  refine ⟨(2 * q.natDegree + 1) * (G + 1), Nat.mul_le_mul_right _ (by have := hs.2.1; omega), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (number_field_finrank_pos.trans_le d).le
  have period_function_space := mul_nonneg G.cast_nonneg H0
  have := log_height_eval_le_2 (H := (G + 1) * H) (by linarith) b n (fun i => eval_int_mv_polynomial u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith
section
variable (loc : ArithmeticMatrix.R.polynomial_system_localization_away) (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (z : complex_valuation_condition C ζ) (G : ConvexEquivariantParametrization (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (is_compatible_lie_extension : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ mem_valuation_subring_of_over G.x) (exists_subst_hom_preserving_constant : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p₀))
  (E : ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : level_complexity_condition C ζ m₀ X)
include loc wt z is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E hX sz fr
theorem divisor_section_valuation_bound {c : ℕ} (aeval_tower_eq_eval_map : c = PolynomialMatrix_4.E 9 X) (t : Fin G.n → G.K) (cont_diff_at_smul_fderiv_apply : ∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) X) :
    ∀ a, weighted_tuple_condition Ψ N e a t → ∀ y (k₀ k : Equ_100) [NumberField k₀] [NumberField k] (η : ℝ) (s : PadicComplexValuation)
    (pt : divisor_section_space_1 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → LatticeSpanningWitness k₀ (SubspaceDivisorData C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  intro a tow y k₀ k _ _ η s pt g d A A' B hy eta_pos l₀ n0 hp h0 hb hd exists_preimage_of_mem_degree_zero hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 is_compatible_lie_extension e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨exists_subst_hom_preserving_constant o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr cont_diff_at_smul_fderiv_apply
  rw [← aeval_tower_eq_eval_map] at hL
  clear aeval_tower_eq_eval_map sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π h_loc_22997 h_loc_14093 mem reduction_of_canonical_height_hypotheses ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) := fun o => by
    rw [residue_congr_mul pt (natCast_mem _ _) (G.matrix_relation_of_mem o), val_nat_cast, hp]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family y hy
  replace adjoint_relation_of_local_coordinates : ∀ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c h) n0
  have h_mem_1321 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (exists_subst_hom_preserving_constant _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (adjoint_relation_of_local_coordinates c h) ((vb (some c)).symm.trans (by rw [q, place_val_zero]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, paired_coordinate_locus_1⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (h_mem_1321 c b), vb, map_mul, h_loc_22997 p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((reduction_of_canonical_height_hypotheses p₁ h₁ T hT).trans_lt (h_loc_14093 p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (h_mem_1321 c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, h_mem_1321 c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, exists_nonarchimedean_approximation, rk⟩ := exists_equivariant_coordinate_extension k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [eval_int_mv_polynomial, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using exists_nonarchimedean_approximation ()
  have wei_121 : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have valuation_le_pow_of_mem_pow : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_loc_20147 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have rational_box_approximation_of_coordinates : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := fun T => by simp [h_loc_20147]
  obtain ⟨H, scaled_pairing_coeff_square_bound⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [scaled_pairing_coeff_square_bound]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    scaled_pairing_coeff_square_bound ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_lt_49 : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := log_height_prod_le_1 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine LatticeSpanningWitness.lattice_spanning_witness_of_partition wt (exi_138 wt (l₀.trans le) rk exists_preimage_of_mem_degree_zero wei_121 (scaled_pairing_coeff_square_bound ▸ hz)) (.tendsto_of_flat_valuation_transfer wt ?_)
  obtain ⟨y', yz, h_arg_13198, h_arg_12210, pair_condition_1, -, h_arg_11629, h_arg_3074, szp_100⟩ := exists_embedding_tensor_retraction E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : EtaleSolution (combined_coordinate E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [h_arg_13198, h_loc_20147]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [pair_condition_1, h_loc_20147]; rfl⟩⟩
  obtain ⟨σ, distinguished_filtration⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, h_arg_3074]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have add_le_mul_add_div := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨combined_coordinate E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    pointed_extension_bound (szp_100 (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_div_le_1 _ _).trans (by linarith [h_lt_49 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_div_le_1 _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_div_le_1 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_lt_49 (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P analytic_derivative_condition_6 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [pair_condition_1, yz, h_arg_11629, if_pos h, mul_div_cancel₀ _ wei_121]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [distinguished_filtration _ (i₁ (tow.2.1 i)), yz, h_arg_3074, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ wei_121)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) number_field_finrank_pos.le)
    rw [scaled_pairing_coeff_square_bound]; push_cast; ring
  · simp only [h_arg_12210, pair_condition_1, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 adjoint_relation_of_local_coordinates ((rational_box_approximation_of_coordinates T).symm.trans (congrArg Subtype.val q))
  · have := place_aeval pt (fun ψ : ↥(insert 0 Ψ) => mem_field_of_mem_valuation_set (hΨ _ ψ.2)) F
    rw [q, place_val_zero] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (distinguished_filtration _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [distinguished_filtration _ (exists_subst_hom_preserving_constant o), hf _ (.inl (exists_subst_hom_preserving_constant o)), vb]
    cases o <;> simp [h_arg_13198, pair_condition_1, h_loc_20147]
  have tez_100 := (valuation_le_pow_of_mem_pow p b).ge.trans_lt (h_loc_14093 p b)
  have complex_differentiable_iff_antilinear_zero : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuation_le_pow_of_mem_pow p b]
  obtain ⟨ϖ, -, h_arg_9419, homogeneous_relation_matrix, sum_109⟩ := eventually_norm_sub_fderiv_le_second_variable _ wei_121 ((valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) p w).2 tez_100)
  obtain ⟨i, hi⟩ := sum_109 w ((p.valuation_le_one_iff _).1 tez_100.le) wei_121
  refine ⟨szp_100 (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 tez_100.le)
    (h_loc_20147 none ▸ SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart _ z.1) (fun _ => ?_) (fun _ c => h_loc_20147 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [distinguished_filtration _ (i₁ q), yz, ← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow]; exact complex_differentiable_iff_antilinear_zero ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_comap_lt_one_iff_map_lt_one _ _ _).2 tez_100).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (coordinate_valuation_of_le h_arg_9419
      (hi.trans_le (pow_le_pow_right_of_le_one' h_arg_9419.le (by omega)))), h_arg_9419, homogeneous_relation_matrix, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, rational_box_approximation_of_coordinates, IntermediateField.coe_pow, map_div₀, map_pow, paired_coordinate_locus_1 p b, valuation_le_pow_of_mem_pow p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, rational_box_approximation_of_coordinates, map_div₀]
      exact div_le_one_of_le₀ ((reduction_of_canonical_height_hypotheses p b T q).trans_eq (valuation_le_pow_of_mem_pow p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, place_val_zero, map_zero]; exact zero_le
    · exact (complex_differentiable_iff_antilinear_zero _ q).trans_le (pow_le_one' tez_100.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, complex_differentiable_iff_antilinear_zero _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le
theorem exists_bounded_irreducibility_constant (symplectic_comparison_of_auxiliary_bounds : PolynomialMethods.analytic_descent_1.bounded_degree_extension_containing_integral) (al : PolynomialMethods.is_dependent_over_set X ζ) (mem_span_variables_of_constant_coeff_zero : m ≤ X) (h_loc_15993 : ∀ ψ ∈ insert 0 Ψ, WeightedIrreducibilityBounds G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, weighted_tuple_condition Ψ N e a t ∧ ∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) X) : ∃ c ≤ PolynomialMatrix_4.E 12 X,
    ∀ y (k : Equ_100) [NumberField k] η (P : ℕ) (s : PadicComplexValuation) (pt : divisor_section_space_1 G.x →+* ℂ),
    C.GeneratedFunctionAlgebra k y → 0 ≤ η → (∀ c, finite_feature_condition η (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1) →
    LatticeSpanningWitness k (SubspaceDivisorData C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = PolynomialMatrix_4.E 9 X := ⟨_, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently := divisor_section_valuation_bound loc wt z G is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, exists_bounded_conjugate_fields⟩ := symplectic_comparison_of_auxiliary_bounds ζ X hX z.1 al
  have period_function_space := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have section_coordinate_condition : ∀ b : F, b.1 ∈ divisor_section_space_1 G.x ∧ WeightedIrreducibilityBounds G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨mem_field_of_mem_valuation_set (hΨ _ h), h_loc_15993 _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.matrix_relation_of_mem o, weighted_irreducibility_at_coordinate hX o⟩
  obtain ⟨M, M0, FreeGradedGenerators, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, WeightedIrreducibilityBounds G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (section_coordinate_condition b).2⟩
  obtain ⟨q, hq, definable_coordinate_bounds⟩ := exists_bounded_common_annihilator hX cF hM
  have AnalyticPolynomials_1 : PolynomialMatrix_4.E 1 X ≤ c₁ := e₁ ▸ exp_bound_mono (by omega) X
  generalize PolynomialMatrix_4.E 1 X = Y at hq AnalyticPolynomials_1
  obtain ⟨g₁, q₁, hg₁⟩ := exists_uniform_specialization_height_bound hq
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  obtain ⟨c, total_degree_X_and_coeff_le_one, hc⟩ : ∃ c, c + c₁ ≤ PolynomialMatrix_4.E 12 X ∧ ∀ P, 2 ≤ P → (fun A => m * ((C.r 3 + 1) * (A + 1) * g) + d * A +
      (C.r 3 + 1) * A + eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (eventually_eq_chart_transition Ψ.card (d * g) P) ≤ P ^ c := by
    have exists_minor_with_bounded_coordinates_1 : X ≤ c₁ := e₁ ▸ le_expansion 9 X
    have h₁ := hX.mono exists_minor_with_bounded_coordinates_1
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ exp_bound_mono (by omega) X)
    have tez_100 : d ≤ PolynomialMatrix_4.E 1 c₁ := by rw [hd]; exact map_bilinear_expression h₁
    have twm_100 : g ≤ PolynomialMatrix_4.E 1 c₁ := by
      rw [Fintype.card_option, Fintype.card_fin] at q₁
      exact hg.trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_right _ q₁) _).trans (map_bilinear_expression h₁))
    have analytic_tensor_entry : c₁ + (M * G.M + 1) ≤ PolynomialMatrix_4.E 1 c₁ := map_bilinear_expression h₁
    have hW := h₁.E 1
    have invariant_period_coefficient := (le_expansion 1 c₁).trans (le_expansion 1 _)
    have h_le_6298 : PolynomialMatrix_4.E 1 (PolynomialMatrix_4.E 1 c₁) + c₁ ≤ PolynomialMatrix_4.E 12 X := le_trans (map_bilinear_expression (hW.E 1)) (by rw [e₁, exp_iterate_add, exp_iterate_add, exp_iterate_add])
    generalize PolynomialMatrix_4.E 1 c₁ = W at tez_100 twm_100 analytic_tensor_entry h_le_6298 hW
    have exists_configuration_pair := assemble_block_matrix hW
    have pd := PolynomialMethods.analytic_descent_1.PadicComplexValuation.const (X := W) d
    have function_subring_on := fun {j j' n d} (n' : PolynomialMethods.analytic_descent_1.PadicComplexValuation j W n) (d' : PolynomialMethods.analytic_descent_1.PadicComplexValuation j' W d) => show PolynomialMethods.analytic_descent_1.PadicComplexValuation _ W (fun P => eventually_eq_chart_transition (n P) (d P) P) from
      (((PolynomialMethods.analytic_descent_1.PadicComplexValuation.const 2).mul .analytic_at_matrix_of).mul (n'.mul d')).add (.const 1)
    have is_term_of_coordinate_selection := function_subring_on (.const Ψ.card) (pd.mul (.const g))
    have pr := PolynomialMethods.analytic_descent_1.PadicComplexValuation.const (X := W) (C.r 3 + 1)
    exact ⟨_, h_le_6298, ((((((PolynomialMethods.analytic_descent_1.PadicComplexValuation.const m).mul ((pr.mul (is_term_of_coordinate_selection.add (.const 1))).mul (.const g))).add (pd.mul is_term_of_coordinate_selection)).add
      (pr.mul is_term_of_coordinate_selection)).add (function_subring_on (is_term_of_coordinate_selection.pow Ψ.card) ((pd.mul is_term_of_coordinate_selection).mul (.const g)))).add ((is_term_of_coordinate_selection.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, total_degree_X_and_coeff_le_one, fun y k _ η P s pt combine_arithmetic_bounds eta_pos hs BinaryPolynomial_1 n0 hp h0 hQ => ?_⟩
  clear total_degree_X_and_coeff_le_one e₁ sz q₁
  replace hc := (hc P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace definable_coordinate_bounds : ∀ b : F, q.eval₂ (eval_int_mv_polynomial fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := PolynomialValuations.eval_residue_eq_zero pt G.matrix_relation_of_mem (mul_mem (natCast_mem _ M) (section_coordinate_condition b).1) (definable_coordinate_bounds b)
    rwa [funext hp, residue_congr_mul pt (natCast_mem _ M) (section_coordinate_condition b).1, val_nat_cast] at this
  obtain ⟨k₀, _, l₀, rational_box_approximation_of_definable_1, r₀⟩ := exists_bounded_conjugate_fields k
  have h_loc_6929 : ∀ o : Option _, o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨rational_box_approximation_of_definable_1, fun c => l₀ (combine_arithmetic_bounds.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := exists_equivariant_coordinate_extension k₀ hq.1 h_loc_6929 definable_coordinate_bounds
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : Equ_100) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ valuation_intertwining_error_le] at i
    have triple_sub_one_mul_eq_zero : analytic_image_condition M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (number_field_finrank_pos (k := k')).le
    have d1 := mul_nonneg d0 eta_pos
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 eta_pos
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (h_loc_6929 o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(log_height_le_finrank_mul_2 _ (one_mem _) one_ne_zero (analytic_image_zero_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((map_eval_int_polynomial (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact definable_coordinate_bounds ⟨b, (hF b).2 h⟩)))
    have mem_subfield_of_algebraic_sequence := log_height_le_finrank_mul_2 (M : k') (one_mem _) one_ne_zero (analytic_image_zero_one.mono M.cast_nonneg) (by simpa using triple_sub_one_mul_eq_zero)
    have u4 := log_height_div_le_1 (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have pair_eq_code_of_equality : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have evr_100 := mat_110 (n := Ψ.card) (d := d * g) eta_pos BinaryPolynomial_1 (A := eventually_eq_chart_transition _ _ P) rfl
  have exists_preimage_of_mem_degree_zero : 0 < eventually_eq_chart_transition Ψ.card (d * g) P := Nat.succ_pos _
  generalize eventually_eq_chart_transition Ψ.card (d * g) P = A at hc evr_100 exists_preimage_of_mem_degree_zero
  have blm_100 := mat_110 (n := A ^ Ψ.card) (d := d * A * g) eta_pos BinaryPolynomial_1 (A := eventually_eq_chart_transition _ _ P) rfl
  have A1 : 0 < eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P = A' at hc blm_100 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (LatticeSpanningWitness.lattice_spanning_witness_of_partition wt (differential_height_nat_cast wt (Nat.mul_pos M0 G.pos)) (LatticeSpanningWitness.lattice_spanning_witness_of_partition wt (R := fun O => ∃ ψ, coordinate_valuation_1 k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (differential_height_data_mono ((wt k).1 Ψ Finset.univ (fun ψ => coordinate_valuation_1 k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => exi_138 wt (l₀.trans l₁) r₁ exists_preimage_of_mem_degree_zero (pair_eq_code_of_equality ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using evr_100))
    ((LatticeSpanningWitness.homogeneous_ideal_linear_specialization wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using blm_100)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, reduction_of_canonical_height_hypotheses⟩ := hQ O b
    have wp := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_loc_14093, homogeneous_relation_matrix, sum_109⟩ := eventually_norm_sub_fderiv_le_second_variable _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => sum_109 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_valuation_intersection_iff.1 (mem_iff_is_integral.2 ⟨q, hq.1, definable_coordinate_bounds ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart O z.1, mem⟩))
      rwa [map_mul, PolynomialValuations.is_unit_of_common_dvd (dvd_mul_right _ _) (exists_adjoin_coeffs_of_valuation_cover nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (pair_eq_code_of_equality ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, coordinate_valuation_of_le h_loc_14093 ((hj ψ).trans_le (pow_le_pow_right_of_le_one' h_loc_14093.le c))⟩⟩,
      π, PolynomialValuations.is_unit_of_common_dvd (dvd_mul_left _ _) (exists_adjoin_coeffs_of_valuation_cover nd), (valuation_comap_lt_one_iff_map_lt_one _ O π).1 h_loc_14093, mem, fun T h => (residue_finrank_bound_of_degree _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (combine_arithmetic_bounds.2.2.2 c c₀))⟩ π).1 (homogeneous_relation_matrix _ ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 (reduction_of_canonical_height_hypotheses T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, exists_ring_maps_with_nilpotent_images, cont_diff_at_smul_fderiv_apply⟩ := tow (ex a)
    exact (nonvanishing_on_closed_ball_of_frequently t cont_diff_at_smul_fderiv_apply _ exists_ring_maps_with_nilpotent_images y k k₁ η _ pt g _ A A' B combine_arithmetic_bounds.1 eta_pos (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono eta_pos le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end
theorem arithmetic_descent_of_monodromy (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (hh : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (field_tower_derivation_property_of_uniformity : PolynomialMethods.analytic_descent_1.power_series_subspace_bound_transfer) (mono : PolynomialMethods.analytic_descent_1.bounded_finset_enlargement_of_alg_indep) (symplectic_comparison_of_auxiliary_bounds : PolynomialMethods.analytic_descent_1.bounded_degree_extension_containing_integral) (free : PolynomialMethods.analytic_descent_1.continuous_measure_condition)
    (loc : ArithmeticMatrix.R.polynomial_system_localization_away) : ArithmeticAlgebra.R.boolean_condition false := by
  intro D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero mem_theta_addition_law_iff
  have complex_linear_part_basis := PolynomialMethods.analytic_descent_1.complex_linear_part_basis
  have fr := free D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero mem_theta_addition_law_iff
  have maximal_valuation_difference := le_expanded_bound_of_level_le 3 R
  have object_condition : PolynomialMethods.A 3 (PolynomialMethods.A 3 R) ≤ PolynomialMethods.A 9 R := (le_expanded_bound_of_level_le 3 _).trans_eq (by rw [iterate_bound_add, iterate_bound_add])
  generalize PolynomialMethods.A 3 R = R₁ at fr maximal_valuation_difference object_condition
  have h₁ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₁ := le_trans prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1 maximal_valuation_difference
  have rR := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1.trans maximal_valuation_difference
  obtain ⟨Y, split_variable_equiv⟩ : ∃ Y, Y = PolynomialMatrix_4.E (20 * R₁ + 20) (PolynomialMatrix_4.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have h_le_4566 : R₁ ≤ Y := split_variable_equiv ▸ (le_expansion _ _).trans (le_expansion _ _)
  have hY := h₁.mono h_le_4566
  have top : PolynomialMatrix_4.E 15 Y ≤ PolynomialMethods.A 9 R := le_trans (by rw [split_variable_equiv, exp_iterate_add, exp_iterate_add]; exact complex_linear_part_basis _ R₁ h₁ (map_bilinear_expression h₁)) object_condition
  obtain ⟨m, em⟩ : ∃ m, m = PolynomialMatrix_4.E 1 Y := ⟨_, rfl⟩
  have h_mem_2325 : Y ≤ m := em ▸ le_expansion 1 Y
  have hm := hY.mono h_mem_2325
  obtain ⟨c, aeval_tower_eq_eval_map⟩ : ∃ c, c = PolynomialMatrix_4.E 12 m := ⟨_, rfl⟩
  have com_124 : m ≤ c := aeval_tower_eq_eval_map ▸ le_expansion 12 m
  obtain ⟨d, bounded_polynomial_projection, hd⟩ : ∃ d, d + c ≤ PolynomialMethods.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := le_expansion 1 c
    exact ⟨PolynomialMatrix_4.E 1 c, le_trans (map_bilinear_expression ((hm.mono com_124).E 1)) (le_trans (by rw [aeval_tower_eq_eval_map, em, exp_iterate_add, exp_iterate_add, exp_iterate_add]) top),
      ((PolynomialMethods.analytic_descent_1.PadicComplexValuation.const (X := c) (C.r 3 + 1)).mul (((PolynomialMethods.analytic_descent_1.PadicComplexValuation.const (C.r 3 + 1)).mul .analytic_at_matrix_of).pow c)).ex (hm.mono com_124)⟩
  refine ⟨m, d + c, by omega, bounded_polynomial_projection, fun y y' k _ ξ P base_bound_of_witness _ BinaryPolynomial_1 => ?_⟩
  have combine_arithmetic_bounds := base_bound_of_witness.1
  have hs := fun c₀ c => finite_feature_height_bound hh base_bound_of_witness c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := tuple_height_nonneg_1 ξ
  generalize ht ξ = η at hs eta_pos ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : LatticeSpanningWitness k (SubspaceDivisorData C ζ m₀ m (d + c) B η k y) B (η / P + B) (CoprimeTripleSequence C y) from
    let ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := key; ⟨F, f1, differential_height_data_mono f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, map_ring_bifiltration_exp_mul_exp⟩
  refine (LatticeSpanningWitness.homogeneous_ideal_linear_specialization wt (W := SubspaceDivisorData C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, pt, X, h_arg_3758, distribution_condition, nR, q⟩ := field_tower_derivation_property_of_uniformity _ (fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PolynomialMethods.analytic_descent_1.theta_coordinate_injection_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (maximal_valuation_difference.trans h_arg_3758) q Function.injective_id combine_arithmetic_bounds.1 n0 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, is_compatible_lie_extension, e0, exists_symplectic_action_with_shift, h_loc_19995, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono h_arg_3758) q.le.1 (exp_bound_mono (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : PolynomialMatrix_4.E (20 * R₁ + 20) X ≤ Y := split_variable_equiv ▸ bound_mono_right _ distribution_condition
    have analytic_at_of_local_condition := (le_expansion _ X).trans l1
    have FreeGradedGenerators := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ PolynomialMatrix_4.E 1 Y := map_bilinear_expression hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ PolynomialMatrix_4.E 1 Y := map_bilinear_expression hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := exists_bounded_irreducibility_constant (m := m) loc wt z G is_compatible_lie_extension e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.mem_of_automorphic_norm_identity⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (h_le_4566.trans h_mem_2325)) symplectic_comparison_of_auxiliary_bounds (PolynomialMethods.analytic_descent_1.is_dependent_over_set_mono_1 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨weighted_irreducibility_zero hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).trdeg_of_independent_coordinate_polynomials hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.cont_diff_and_polynomial_of_linear_generators i).mono analytic_at_of_local_condition⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans h_mem_2325)⟩
    rw [← aeval_tower_eq_eval_map] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η _ _ pt combine_arithmetic_bounds eta_pos (hs c₀) (BinaryPolynomial_1.trans PP) n0 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.field_tower_derivation_property_of_uniformity ψ (hΨ ψ h).2 u)) fun p b => b.2).mono (fun _ h => h.mono eta_pos (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg eta_pos P0.le]
end finite_scale_index.H.U.AffineLieDomainMap
