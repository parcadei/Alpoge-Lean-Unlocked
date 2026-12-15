module
public import P.FiniteSetLogBound_M32997
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M06258
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.ExistsAlgebraicallyClosedLift_M24542
public import P.ValEqHomOfMem_M96831
public import P.NumberFieldExtensionConditionProved_M37512
public import P.AevalMatrixDet_M62920

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101
namespace height_discriminant_specialization_criterion
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem residue_congr_mul {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [PolynomialExpansion_3.val_eq_hom_of_mem z hp, PolynomialExpansion_3.val_eq_hom_of_mem z hq,
    PolynomialExpansion_3.val_eq_hom_of_mem z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem val_100 : z.val 1 = 1 := by
  rw [PolynomialExpansion_3.val_eq_hom_of_mem z z.A.one_mem]
  exact z.φ.map_one

theorem monomial_action_formula {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra eva_108
  have := residue_congr_mul z hp hi
  rw [mul_inv_cancel₀ eva_108, val_100, h, zero_mul] at this
  exact one_ne_zero this

theorem map_inv_of_mem {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [PolynomialExpansion_3.val_eq_hom_of_mem z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := residue_congr_mul z hp hi
    rw [mul_inv_cancel₀ h0, val_100] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem place_val_zero : z.val 0 = 0 := by
  rw [PolynomialExpansion_3.val_eq_hom_of_mem z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem place_weight_reindex {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    adelic_height j u a b = adelic_height j' u' a' b' := by
  unfold adelic_height
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem polynomial_bounded_mono_2 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded_1 e P) : Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_of_size_mono_1 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : Alg_102 e y p) : Alg_102 e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, polynomial_bounded_mono_2 h hPb, hPe⟩

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def coeff_auxiliary_monomial {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem bounded_auxiliary_monomial_coeff {ι : Type} (n : ℕ) (α : Fin n → ι) : Bounded_1 (n + n) (coeff_auxiliary_monomial n α) := by
  obtain ⟨-, -, hX, -⟩ := bombieri_lang_height_conjecture_holds_1 (ι ⊕ Unit) (Fin n) 0 0 0 0
  have h_loc_5629 : ∀ k : Fin n, Bounded_1 n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, ten_101, -⟩ := bombieri_lang_height_conjecture_holds_1 (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      bombieri_lang_height_conjecture_holds_1 (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := bombieri_lang_height_conjecture_holds_1 (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (ten_101 (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bombieri_lang_height_conjecture_holds_1 (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => h_loc_5629 k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem aeval_coefficient_monomial {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (coeff_auxiliary_monomial n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (coeff_auxiliary_monomial n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [coeff_auxiliary_monomial, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [coeff_auxiliary_monomial, hc, mul_assoc]

theorem specialization_of_unit_coordinates {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : FieldValuedPoint K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (wed_100 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    coordinate_minor x' v' I ∈ z.A ∧ z.val (coordinate_minor x' v' I) = coordinate_minor x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (wed_100 _ _).1 (hxi _), ?_⟩
    rw [residue_congr_mul z (wed_100 _ _).1 (hxi _), map_inv_of_mem z (hx _).1 (hxi _), (wed_100 _ _).2, (hx _).2]
  have h := PolynomialExpansion_3.specialize_mv_polynomial z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [PolynomialResultant.aeval_matrix_det, PolynomialResultant.aeval_matrix_det] at h
  simpa [coordinate_minor, W] using h

theorem nonsingular_system_of_jacobian (h_loc_17789 : Field.uniform_polynomial_condition) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (aev_100 : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      Tangent_1 ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (der_108 aev_100 (IntermediateFieldPolynomials_3.exists_algebraically_closed_lift x' ∘ I ∘ (Fintype.equivFin σ).symm)) = coordinate_minor x' v' I := by
  open IntermediateFieldPolynomials_3 in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := exists_algebraically_closed_lift x'
  have hcomp : ι ∘ x₀ = x' := algebra_map_comp_generator_lift x'
  have exi_115 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [map_aeval_int, hcomp]
  have house_zero_2 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [exi_115, hzero', map_zero])
  have dif_105 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [exi_115]
  have h_loc_21084 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := h_loc_17789 σ ν (gen x') ρ x₀ (gen_lift_eq_top x') house_zero_2 dif_105 h_loc_21084
  obtain ⟨-, -, hδ, hsum⟩ := has_deriv_at_radial_eval
  refine ⟨fun s l => ι (aev_100 s (x₀ l)), aev_100.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, exi_115]
  · rw [der_108, RingHom.map_det, coordinate_minor, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end height_discriminant_specialization_criterion

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep height_discriminant_specialization_criterion
open Fintype (card)

theorem arithmetic_polynomial_bound_holds_5 : polynomial_evaluation_of_finite_log_bound := by
  classical
  intro h_loc_17611 h_exists_155 hMin h_loc_17789 G G₁ H G' h_le_3989 exists_bihomogeneous_coordinates h_mem_229 h_ne_zero_976 h_arg_12980 h_arg_11011 g σ ν _ _ _ _ ρ hcard hρ F _ _ exists_weighted_homogeneous_monic_relation x v a b hT
    hS h_ne_28 h_loc_6251 h_arg_10105
  obtain ⟨coefficient_norm_4, hGH, hL2⟩ := h_le_3989
  have hG : Num_100 G := coefficient_norm_4.1
  have hH : Num_100 H := hL2.1
  have h_le_1592 : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((coefficient_norm_4.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with h_arg_12093
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.weight_lt_of_boundary_bound g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.add_two_le_majorant_1 g)
    exact hH.mat_101 (hH.mat_101 h2 h1) (hH.up h1 (by norm_num))
  have h_le_687 : H g₀ ≤ H^[4] g := hH.apply_le_iterate_succ hg₀
  set S : ℝ := ∑ l, ht (x l) with h_arg_6805
  have h_mem_412 : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up h_le_687 (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.add_two_le_majorant_1 g₀; omega : 1 ≤ H g₀)) h_mem_412
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => ht_nonneg_of_number_field _) (Finset.mem_univ l)
  have h_loc_12568 : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    have hx0 := ht_nonneg_of_number_field (x t.1)
    have hxt := hxS t.1
    have h_loc_11089 : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [h_arg_12093]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [h_loc_11089]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, h_le_5730⟩ := h_exists_155
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, h_arg_3005, hg₁, hX⟩ := h_arg_11011 X₀ g₀ S _ ω hτ hω (h_le_5730 H g₀ S h_mem_412)
  have h_le_5533 : g ≤ g₁ := le_trans (by nlinarith) h_arg_3005
  have h_le_2344 : g₁ ≤ H^[4] g := hg₁.trans h_le_687
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (h_le_1592 k g₁).trans ((hH.1.iterate k h_le_2344).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.iterate_le_size_add_mul (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.Pol_100 g₁ := hX.1
  have h_loc_24809 : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => aeval_coefficient_monomial (minpoly ℚ (x l)) (g + 1) (h_loc_24809 l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, over_object, hD, hx', com_102, hgen⟩ := h_ne_zero_976 X g₁ (σ ⊕ ν) F x
    (fun l => coeff_auxiliary_monomial (g + 1) fun k => α (l, k)) hXs
    (fun l => polynomial_bounded_mono_2 (by nlinarith) (bounded_auxiliary_monomial_coeff _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans h_le_5533)
  set g₂ := G^[3] g₁
  have hle_126 : ∀ k, k ≤ 96 → X.Wro_100 G (G^[k] g₁) S := fun k hk =>
    h_loc_17611 G G₁ X g₁ (G^[k] g₁) k S hG (hG.le_iterate_of_growth k g₁) le_rfl
      (fun c _ => (hG.iterate_le_size_add_mul (by omega) le_rfl).trans (coefficient_norm_4.2 c)) hX
  have hX₂ : X.Wro_100 G g₂ S := hle_126 3 (by norm_num)
  have eva_108 : ¬ Exceptional_1 (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, h_loc_9104⟩ := hle_126 4 (by norm_num)
    exact fun h => h_loc_9104 (Or.inl h)
  have h_loc_8050 : point_complexity_bound (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.le_iterate_of_growth 4 g₁)).resolve_left eva_108
  have h_loc_9687 : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : FinitelyIndexedField := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, h_loc_9687⟩
  have h_le_1352 : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, Alg_102 (G g₁) E.y (x' l) := fun l => (hx' l).1
  have h_loc_7623 : ∀ l, Alg_102 (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (exists_bihomogeneous_coordinates.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have bounded_field_representation_one : Bounded_1 (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (bombieri_lang_height_conjecture_holds_1 (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, Alg_102 (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (exists_bihomogeneous_coordinates.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, polynomial_bounded_mono_2 (h_le_5533.trans (hG.le_iterate_of_growth 1 g₁)) (hρ i), bounded_field_representation_one, by simp, by simp⟩
  have hri : ∀ i, Alg_102 (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (exists_bihomogeneous_coordinates.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → Alg_102 (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    h_loc_8050 p (alg_of_size_mono_1 (hG.iterate_le_size_add_mul (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have h_mem_452 : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (h_loc_7623 l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    monomial_action_formula z (PolynomialExpansion_3.specialize_mv_polynomial z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(PolynomialExpansion_3.specialize_mv_polynomial z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : Specialises_1 x' x := fun p hp => by
    rw [← (PolynomialExpansion_3.specialize_mv_polynomial z x' x hxA p).2, hp, place_val_zero]
  have hdet' := number_field_embedding_condition_holds_2 σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := exists_bihomogeneous_coordinates.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨h_le_1352.trans (hG.le_iterate_of_growth 1 g₁), h_loc_12568.trans (h_le_5533.trans (hG.le_iterate_of_growth 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, polynomial_bounded_mono_2 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (PolynomialExpansion_3.specialize_mv_polynomial z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, place_val_zero] at this
    exact this.symm
  exfalso
  obtain ⟨v', aev_100, h_loc_21899, exh_100⟩ := nonsingular_system_of_jacobian h_loc_17789 ρ x' hzero' hdet' hind
  obtain ⟨-, h_le_85, h_mem_1544⟩ := h_mem_229 g₁ σ ν K₁ ρ x' v' (hcard.trans h_le_5533) (fun i => polynomial_bounded_mono_2 h_le_5533 (hρ i)) h_loc_21899
  have intermediate_field_valuation_condition_holds_3 : ∀ s l, Alg_102 (G (G g₁)) E.y (v' s l) := fun s l =>
    (exists_bihomogeneous_coordinates.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_le_85 s l)
  have hsj : ∀ I, Alg_102 (G (G g₁)) E.y (coordinate_minor x' v' I) := fun I =>
    (exists_bihomogeneous_coordinates.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_mem_1544 I)
  have h_lt_65 : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (intermediate_field_valuation_condition_holds_3 s l)
  have h_loc_23247 := number_field_descent_condition_holds number_field_extension_condition_proved σ ν K₁ F ρ z x' v' x v h_loc_21899 hT hxA h_lt_65
  have blo_104 := fun I => specialization_of_unit_coordinates z x' v' x v hxA h_mem_452 (fun s l => ⟨h_lt_65 s l, h_loc_23247 s l⟩) I
  let B := {I : σ → σ ⊕ ν // coordinate_minor x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => IntermediateFieldPolynomials_3.exists_algebraically_closed_lift x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have h_loc_9729 : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 h_le_5533
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.lev_100 (i := 0) (h_loc_12568.trans h_le_5533) (hcard.trans h_le_5533)
    exact hG.up (hG.lev_100 h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → Alg_102 (G^[k] g₁) E.y p → Alg_102 g₂ E.y p := fun hk hp =>
    alg_of_size_mono_1 (hG.iterate_le_size_add_mul hk le_rfl) hp
  have hfr := h_arg_12980 X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (IntermediateFieldPolynomials_3.exists_algebraically_closed_lift x')
    (card σ) aev_100 B u hX₂ over_object hD (IntermediateFieldPolynomials_3.gen_lift_eq_top x') h_loc_9729
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (blo_104 β.1).2
        rw [← exh_100 β.1] at h
        change z.val (algebraMap (gen x') K₁ (der_108 aev_100 (u β))) = _ at h
        rw [h0, map_zero, place_val_zero] at h
        exact h.symm), by
      change Alg_102 g₂ E.y (algebraMap (gen x') K₁ (der_108 aev_100 (IntermediateFieldPolynomials_3.exists_algebraically_closed_lift x' ∘ β.1 ∘ _)))
      rw [exh_100 β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z h_loc_8050 (fun y hy => (com_102 y hy).2) (fun w => ⟨a w, h_ne_28 w⟩) (fun w => ⟨b w, h_loc_6251 w⟩)
  have heq : adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b =
      adelic_height (fun β => z.val (algebraMap (gen x') K₁ (der_108 aev_100 (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, h_ne_28 w⟩) (fun w => ⟨b w, h_loc_6251 w⟩) := by
    refine place_weight_reindex _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (der_108 aev_100 (IntermediateFieldPolynomials_3.exists_algebraically_closed_lift x' ∘ a w ∘ _)))
      rw [exh_100, (blo_104 _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (der_108 aev_100 (IntermediateFieldPolynomials_3.exists_algebraically_closed_lift x' ∘ b w ∘ _)))
      rw [exh_100, (blo_104 _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [h_arg_6805, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast h_le_5533.trans (hG.le_iterate_of_growth 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_mem_842 : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 h_mem_842
  rw [heq, hsum] at h_arg_10105
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end w_arith.V.EffectiveHeightBounds.Moc_101
