import P.SquareCornerBounds_M28939
import P.PointedSubmoduleFiniteness_M89640
import P.ExistsExponentialCountingParameters_M43507
import P.TransferOfAlgebraicIndependentImages_M79576
import P.BilinearOperationBound_M64573
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem polynomial_bound_sup_rational_blocks (l : ComplexMatrixIdentities) {𝔲 : Sub r} {c : ℕ} (s : PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, rational_block_condition A) → PolynomialExpressionBound 𝔩 N → PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ A ∈ bounded_doubled_coordinates g 𝔲, exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.group_field_condition g r).1 ℚ).1 _).1 ((l.group_field_condition g r).2.2.1 γ hγ).1
    have := (((l.group_field_condition g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [PlaceSpecialization])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← germ_value_mul, mul_inv_cancel, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [bilinear_operation_bound]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have galois_valuation_estimate := lie_le_block_normalizer l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (bounded_doubled_coordinates g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((bounded_doubled_coordinates g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (galois_valuation_estimate hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (galois_valuation_estimate hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : bounded_doubled_coordinates g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := bounded_doubled_coordinates g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth
end
namespace differentiable_function_integral_estimate.L
open Matrix Complex SiegelGeometry is_admissible_matrix is_admissible_matrix.PointedDifferentialAlgebra
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds TorusCoordinateRealization NormalizedWeightCoordinates integral_differential_tensor_lattice arithmetic_lie_lift map_mod_principal InvolutionPreservingRepresentation)
variable {g r : ℕ}

theorem exists_bounded_integer_solution {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (exists_bounded_integral_solution : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (exists_symplectic_action_with_shift : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {measure_parameter : ℂ} (t0 : measure_parameter ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / measure_parameter) ^ z i := by
  classical
  have bracket_quadratic_form_le : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have h_loc_16016 : (1 : ℤ) ≤ N := by exact_mod_cast exists_symplectic_action_with_shift
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have power_growth_estimate_of_le_pow := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have lie_102 : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_bounded_integral_solution (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [exists_symplectic_action_with_shift]⟩
      · exact ⟨by simp, fun i' => by simp [exists_symplectic_action_with_shift]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [exists_symplectic_action_with_shift],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (lie_102 _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have dot_product_singleton_words : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => power_growth_estimate_of_le_pow l (y.1 ▸ y.2)
        simp [m1, dot_product_singleton_words]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, bracket_quadratic_form_le, w ▸ y]
          · simp [w])⟩
  clear exists_bounded_integral_solution lie_102 ne n1 power_growth_estimate_of_le_pow hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using le_one_sub_inv_mul (.inl i)
  have map_zeta_ratio_inv_action : ∑ i, z i = 0 := by simpa using le_one_sub_inv_mul (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, prod_zpow_eq_zpow_sum t0, map_zeta_ratio_inv_action, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases frame_residual : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ frame_residual)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [frame_residual, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := le_one_sub_inv_mul (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [prod_zpow_eq_zpow_sum frame_residual, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem exists_bounded_monomial_relation {M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {s : Finset (InvolutionPreservingRepresentation r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => map_mod_principal S.1 m.1)
    (c : analytic_index_space r → FiniteRelationWitnesses g M) (k : is_admissible_complex_matrix g r M) : ∃ (q₀ : ℕ) (β β' : is_admissible_complex_matrix g r M →₀ ℕ), 0 < q₀ ∧ monomial_compatibility 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := exists_matrix_denominator (of fun (m : s) (_ : Unit) => exi_110 k.1 ⬝ᵥ (e m).1 *ᵥ exi_110 k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (exi_110 k.1 ⬝ᵥ (e m).1 *ᵥ exi_110 k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (exi_110 k.1 ⬝ᵥ (e m).1 *ᵥ exi_110 k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (is_admissible_complex_matrix g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, map_mod_principal S m.1 • e m).1 *ᵥ v = ∑ m : s, map_mod_principal S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have eval_product_coeff_relation : (⟨S, hS⟩ : 𝔲) = ∑ m : s, map_mod_principal S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (map_mod_principal S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← eval_product_coeff_relation] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (exi_110 none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (exi_110 k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem exists_finite_extension_of_bounded_powers (k : Equ_100) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : Equ_100, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 representation_mem_of_pair m using h
  choose S c power_series_ideal_1 using fun i => integral_family_over_fraction_field (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := coordinate_reduction_hom k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => power_series_ideal_1 i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (representation_mem_of_pair i)
theorem exists_homogenization_prod_le_sum (h0 : integral_differential_tensor_lattice) (k : Equ_100) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    exists_homogenization (∏ i ∈ s, x i) ≤ ∑ i ∈ s, exists_homogenization (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (height_zpow_2 h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (bounded_algebraic_integer_mul h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem matrix_bound_of_lattice_data (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (X : complex_span_of_rational_vectors.Ext) (h0 : integral_differential_tensor_lattice) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition)
    (lc : ∀ g M, Ari_100 7 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
      ∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ PolynomialMatrix_4.E 40 R) : coefficient_growth_of_conjugate_order := by
  classical
  intro g M lv r 𝔲 D R ⟨exists_common_period_mod_ideal, hn, hα, sp⟩
  have hM : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  have hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := le_trans (Nat.le_add_left _ g) ((PolynomialMatrix_4.le_expansion 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans exists_common_period_mod_ideal.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans exists_common_period_mod_ideal.2
  have maximal_valuation_difference : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, affine_lie_morphism_of_torsion_fixed⟩ := galois_equivariant_correspondence_growth.valuation_growth_sequence_bound G l b
    (exists_congruent_lift_of_small_coordinates g M ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, exists_bounded_integral_solution⟩ := period_coordinate_list.pointed_submodule_finiteness (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R exists_common_period_mod_ideal
  have h_loc_15100 := le_refl R
  have relation_factorial_bound := le_refl (PolynomialMatrix_4.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, assemble_modular_levels⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (is_admissible_complex_matrix g r M)) +
    Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := ((((labeled_family_agreement.const C).mul labeled_family_agreement.analytic_at_matrix_of).pow (PolynomialMatrix_4.E 40 R)).add (labeled_family_agreement.const R)).differential_elimination_bound (c' := PolynomialMatrix_4.E 45 R) (by
    rw [← assemble_modular_levels, ← eB]; exact (PolynomialMatrix_4.con_101 (k := 44) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))))
  have M0 := lv.1
  generalize PolynomialMatrix_4.E 40 R = c₁ at lc hc
  generalize PolynomialMatrix_4.E 45 R = c₂ at eval_eq_zero_of_aeval_eq_zero_of_indep
  clear relation_factorial_bound be hR exists_common_period_mod_ideal lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, CompatibleLevelOperators, ⟨s, cc, hs, x0, x1⟩, -⟩ := affine_lie_morphism_of_torsion_fixed p pm
  clear affine_lie_morphism_of_torsion_fixed
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T CompatibleLevelOperators.1)
  have t0 := (ht_nonneg_of_number_field y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : is_admissible_complex_matrix g r M → ℂ, ∀ k, is_admissible_matrix.co M T k = is_admissible_matrix.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, is_admissible_matrix.co M T k = is_admissible_matrix.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have exists_rational_intertwiner_of_weight_vanishing : ∀ i, is_admissible_matrix.compare_compatible_matrix_images D.α (is_admissible_matrix.co M T) i = is_admissible_matrix.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [is_admissible_matrix.compare_compatible_matrix_images, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, dist_le_of_observable_family_close.θ, ← PointedDifferentialAlgebra.coordinate_estimate_eq ((D.sep p pm T CompatibleLevelOperators.1).2 ⟨1, one_mem _, T, CompatibleLevelOperators, (is_admissible_matrix.one_matrix_action T).symm⟩), definable_coordinate_bounds, exists_rational_intertwiner_of_weight_vanishing, exists_rational_intertwiner_of_weight_vanishing,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ exists_homogenization (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := normalized_height_eq_log_height_div_degree h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, transcendence_basis_specialization_step, hβ⟩ := exists_bounded_monomial_relation hs cc j
    obtain ⟨γ, f, symmetric_shear_conjugation, hf⟩ := D.gen T CompatibleLevelOperators.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, transcendence_basis_specialization_step⟩, ⟨transcendence_basis_specialization_step.1.symm, fun S x => (transcendence_basis_specialization_step.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_bounded_integer_solution (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (exists_bounded_integral_solution ι R A a x).2) maximal_valuation_difference
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (exists_rational_intertwiner_of_weight_vanishing i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => symmetric_shear_conjugation k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at le_one_sub_inv_mul
    refine ⟨q, a1, a2, le_one_sub_inv_mul ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [le_one_sub_inv_mul]
    refine (exists_homogenization_prod_le_sum h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [height_zpow_2 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((coordinate_height_le_2 h0 y _).trans hh) (homogenization_nonneg h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, transform_generated_degree, map_affine_points⟩ := exists_finite_extension_of_bounded_powers k (x := fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.exponential_period_and_fourth_power M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := exists_extension_matrix_data K
  have hU : ∀ j, exists_homogenization (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (scaled_correction_lift h0 K (map_affine_points (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (map_affine_points (some _)) (zpow_mem (map_affine_points (some _)) _)⟩)
    ⟨CompatibleLevelOperators.1, map_affine_points none, fun i => by rw [definable_coordinate_bounds, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, galois_equivariant_correspondence_growth.analytic_graph_vanishing l D pm CompatibleLevelOperators (galois_equivariant_correspondence_growth.polynomial_bound_sup_rational_blocks l (exists_bounded_polynomial_lift_2 ((doubled_coordinates_index_bound X D.symm).2 R sp)) _ N
    (galois_equivariant_correspondence_growth.witt_lift_le_arithmetic_lift l galois_equivariant_correspondence_growth.orthogonal_splitting_bot CompatibleLevelOperators.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (ht_nonneg_of_number_field _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) eval_eq_zero_of_aeval_eq_zero_of_indep))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast transform_generated_degree.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have le_one_sub_inv_mul := Finset.sum_le_card_nsmul Finset.univ (fun i : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => exists_homogenization (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (bounded_algebraic_integer_mul h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (map_affine_points (some _))
      (zpow_mem (map_affine_points (some _)) _)).trans (by
      have := height_zpow_2 h0 K (x := u i.2) (map_affine_points (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at le_one_sub_inv_mul
  rw [height_eq_of_complex_coordinates_eq h0]
  have iterate_two_pow_le_ack := le_one_sub_inv_mul.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 iterate_two_pow_le_ack
  change _ + ∑ i : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M, exists_homogenization (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end differentiable_function_integral_estimate.L
