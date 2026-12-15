module
public import P.ResidueCongrMul_M62659

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open NumberField MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

section Values
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom_of_mem {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z (add_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_add]; rfl

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_mul]; rfl

theorem val_nat_cast (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [val_eq_hom_of_mem z (natCast_mem _ k), hk, map_natCast]

theorem val_100 : z.val 1 = 1 := by simpa using val_nat_cast z 1

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using place_val_zero z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      has_value_at_add z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem has_value_at_prod {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_100 z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      residue_congr_mul z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem valuation_bound_of_curve_expansion {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using has_value_at_prod z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem value_inv_nat_cast [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [val_nat_cast, place_val_zero] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := residue_congr_mul z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, val_100, val_nat_cast] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem absolute_value_linear_combination_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨measure_parameter, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨measure_parameter, fun s => ?_⟩
  rw [hf s]
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : SmoothHomogeneousPresentation) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem theta_coordinate_product_derivation (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : thr_101 S θ lam y j b l ε ∈ specialization_at_marked_point S θ lam y hθ n aev_100 := by
  simp only [specialization_at_marked_point, derivation_minor_term, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem theta_coordinate_derivation_relation (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    theta_product_generator_2 S θ lam y hθ j b i l ∈ specialization_at_marked_point S θ lam y hθ n aev_100 := by
  simp only [specialization_at_marked_point, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem theta_integer_coefficient_identity (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (j : Fin N) : ((n j : gen (theta_coordinate_products θ lam y)))⁻¹ ∈ specialization_at_marked_point S θ lam y hθ n aev_100 := by
  simp only [specialization_at_marked_point, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem theta_derivation_basis_relation (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (β : Fin d → gen (theta_coordinate_products θ lam y)) (hβ : ∀ i, β i ∈ derivation_minor_term S θ lam y)
    (h0 : derivation_divergence S θ lam y aev_100 β ≠ 0) : β ∈ frames S θ lam y aev_100 ∧
      derivation_divergence S θ lam y aev_100 β ∈ specialization_at_marked_point S θ lam y hθ n aev_100 := by
  have hF : β ∈ frames S θ lam y aev_100 := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [specialization_at_marked_point, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem theta_coordinate_derivation_specialization (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    {F : Type} [Field F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F) (hA : ∀ t ∈ specialization_at_marked_point S θ lam y hθ n aev_100, t ∈ z.A)
    (hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (exi_109 S θ lam y j b) ≠ 0) :
    z.val (thr_101 S θ lam y j b l ε) =
      z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b) + ((ε : ℕ) : F) := by
  have h_loc_14464 := hA _ (theta_coordinate_product_derivation S θ lam y hθ n aev_100 j b l ε)
  have mat_106 := normalized_coordinate_mem S θ lam y z hx j l
  have hpb := normalized_coordinate_mem S θ lam y z hx j b
  have hyb : exi_109 S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, place_val_zero])
  have hq : thr_101 S θ lam y j b l ε - ((ε : ℕ) : gen (theta_coordinate_products θ lam y)) ∈ z.A := sub_mem h_loc_14464 (natCast_mem _ _)
  have hK : (thr_101 S θ lam y j b l ε - ((ε : ℕ) : gen (theta_coordinate_products θ lam y))) * exi_109 S θ lam y j b =
      exi_109 S θ lam y j l := by
    simp [thr_101, div_mul_cancel₀ _ hyb]
  have h1 := residue_congr_mul z hq hpb
  rw [hK] at h1
  have h2 : z.val (thr_101 S θ lam y j b l ε) =
      z.val (thr_101 S θ lam y j b l ε - ((ε : ℕ) : gen (theta_coordinate_products θ lam y))) + ((ε : ℕ) : F) := by
    rw [← val_nat_cast z (K := gen (theta_coordinate_products θ lam y)) (ε : ℕ), ← has_value_at_add z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem exists_theta_chart_derivation_relations (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F)
    (hA : ∀ t ∈ specialization_at_marked_point S θ lam y hθ n aev_100, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (exi_109 S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (thr_101 S θ lam y j b l (ε l)) ≠ 0) :
    z.val (row_100 S θ lam y hθ n o j₀ aev_100 J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show exi_109 S θ lam y j b = 0 from Subtype.ext h0, place_val_zero])
  have h_loc_477 : ∀ l ∉ S.ω.Λ b, thr_101 S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, place_val_zero])
  rw [exists_projective_differential_coordinates S θ lam y hθ n o w hy j₀ aev_100 J j b hyb ε hε0 h_loc_477]
  have hc : ∀ i l, theta_product_generator_2 S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (theta_coordinate_derivation_relation S θ lam y hθ n aev_100 j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else thr_101 S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (theta_coordinate_product_derivation S θ lam y hθ n aev_100 j b l (ε l))
  have h_loc_6259 : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else thr_101 S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact val_100 z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      derivation_divergence S θ lam y aev_100 (fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : derivation_divergence S θ lam y aev_100 (fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (theta_derivation_basis_relation S θ lam y hθ n aev_100 _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (theta_integer_coefficient_identity S θ lam y hθ n aev_100 j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, theta_product_generator_2 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else thr_101 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have h_loc_5629 : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, theta_product_generator_2 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else thr_101 S θ lam y j b (τ i) (ε (τ i)))) *
      derivation_divergence S θ lam y aev_100 (fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [residue_congr_mul z (pow_mem hinv _) (sum_mem fun τ _ => h_loc_5629 τ), valuation_bound_of_curve_expansion z hinv,
    value_inv_nat_cast z _ (hy j).1 hinv, place_val_linear_combination z _ _ fun τ _ => h_loc_5629 τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [residue_congr_mul z (hp τ) (hlj τ), has_value_at_prod z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [residue_congr_mul z (hc _ _) (hg _), h_loc_6259]]
  ring

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
