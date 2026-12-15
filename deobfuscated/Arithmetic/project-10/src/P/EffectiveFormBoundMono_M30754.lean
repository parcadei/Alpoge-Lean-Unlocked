module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem val_eq_hom_of_mem (z : FieldValuedPoint K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold FieldValuedPoint.val; simp [h]

private theorem place_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ

private theorem val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]; exact map_one z.φ

private theorem specialization_bound_of_alg_size (z : FieldValuedPoint K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [val_eq_hom_of_mem z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem add_two_sq_le_window (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem prime_power_window_bounds_1 (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  nlinarith [add_two_sq_le_window hG b]

private theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem iterate_le_lift (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (maj_100 hL.1 hk hb).trans (hL.2 b')

private theorem add_mul_le_iterate (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := add_two_sq_le_window hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section CommonModulusApproximation_1

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

private theorem sized_mono {g g' : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized_1 g X y c w) :
    Sized_1 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => alg_111 h (hS.size.1 j),
    fun l => alg_111 h (hS.size.2.1 l), fun i => alg_111 h (hS.size.2.2 i)⟩

private theorem subgroup_growth_subset {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : subgroup_growth_condition g y S) (hS : S' ⊆ S) : subgroup_growth_condition g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev reconstruction_field (X : FieldWithFinitelyGeneratedSubfield) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : FinitelyIndexedField where
  K := X.K
  τ := τ
  y := y
  indep := h

end CommonModulusApproximation_1

private theorem coo_100 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : der_108 d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold der_108
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : bounded_field_coordinates e r t) : bounded_field_coordinates e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev embedded_coordinate_family (X : FieldWithFinitelyGeneratedSubfield) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // der_108 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem scaled_affine_bound_of_product_bound {Λ J K t s n g : ℝ} (h_le_8059 : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (blo_104 : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add h_le_8059 (hs.trans (mul_le_mul_of_nonneg_right hn blo_104))) hK
  linarith

private theorem scaled_sum_bound_of_index_le {Λ J N K s m : ℝ} (h_le_8059 : Λ ≤ J) (hN : 0 ≤ N) (h_loc_11169 : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm h_loc_11169
  have h2 := mul_le_mul_of_nonneg_right h_le_8059 hN
  linarith

private theorem mul_le_of_scaled_comparison {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (blo_104 : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM blo_104
  linarith

private theorem half_product_le_of_error_bound {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem affine_bound_of_two_summands {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (blo_104 : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem exists_finite_orbit_approximation {G : ℕ → ℕ} (hG : Num_100 G) (gate : iterate_bound_intermediate_field_condition G) (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : Sized_1 g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, Alg_102 g y (ξ β i)) (hj : ∀ β, der_108 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          bounded_field_coordinates (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ blo_104 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (der_108 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [der_108, Matrix.det_isEmpty, val_100]
    rw [h1] at hle
    have h0 : adelic_height (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [adelic_height]
    have prime_bound_le : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have continuous_matrix_eq : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [add_two_sq_le_window hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [log_abs_discr_nonneg_2 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem uniform_point_condition_of_lift : uniform_point_condition_1 := by
  intro compare G G' hL exists_bihomogeneous_coordinates exists_bounded_rational_representation contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n aev_100
    T₀ hT B _ u hnB hu h_loc_2086
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := prime_power_window_bounds_1 hG g
  obtain ⟨ψ, Sc, h_arg_11418, h_arg_13639, h_arg_9571, h_arg_12833, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n aev_100 T₀ hT B u hnB hu h_loc_2086
  have h_loc_12930 : card (embedded_coordinate_family X ι u) ≤ G g := by
    calc card (embedded_coordinate_family X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨h_arg_12116, h_arg_6831, hgate⟩ := exists_finite_orbit_approximation hG gate (G g) X y c w (sized_mono hg0 hS) (embedded_coordinate_family X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) h_loc_12930 (fun β i => alg_111 hg0 (hu _ _)) fun β => β.2
  obtain ⟨h_arg_9210, h_arg_7130, hR1⟩ := exists_bounded_rational_representation (reconstruction_field X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => alg_111 hg0 (hS.size.1 j)⟩
    (subgroup_growth_subset h_arg_13639 h_arg_12833) fun f hf => by have h := h_arg_9571 f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (prime_power_window_bounds_1 hG _)
  obtain ⟨h_arg_8462, h_arg_4523, h_le_389⟩ := exists_bounded_rational_representation (reconstruction_field X y hS.indep) (G (G g)) (γ ⊕ μ) (Sum.elim c w) h_arg_12116
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => alg_111 hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    h_arg_6831 fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, hlo_105, h_loc_3583, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (der_108 aev_100 (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ Alg_102 g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (der_108 aev_100 (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (coo_100 (h_loc_2086 q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (h_loc_2086 a).1, (h_loc_2086 a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    maj_100 (i := 1) hG h1 le_rfl
  have one_le_secondary_scale : G g ≤ G (G g) := hi 2 (by norm_num)
  have card_le_y : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have sigma_orbit_bound : G (G g) ≤ G (G (G g)) := maj_100 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have h_le_7661 : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [add_two_sq_le_window hG g]) card_le_y
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [add_two_sq_le_window hG g]
  refine ⟨h_arg_11418 ∪ h_arg_12116 ∪ h_arg_9210 ∪ h_arg_8462 ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ h_arg_11418.card + h_arg_12116.card + h_arg_9210.card + h_arg_8462.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := h_arg_13639.1
          have := h_arg_6831.1
          have := h_arg_7130.1
          have := h_arg_4523.1
          omega
      _ ≤ G^[4] g := (add_mul_le_iterate (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := iterate_le_lift hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ h_arg_11418 ∨ x ∈ h_arg_12116 ∨ x ∈ h_arg_9210 ∨ x ∈ h_arg_8462 ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact alg_111 (iterate_le_lift (k := 1) hL (by norm_num) le_rfl) (h_arg_13639.2 x hx)
    · exact alg_111 (iterate_le_lift (k := 2) hL (by norm_num) le_rfl) (h_arg_6831.2 x hx)
    · exact alg_111 (iterate_le_lift (k := 2) hL (by norm_num) le_rfl) (h_arg_7130.2 x hx)
    · exact alg_111 (iterate_le_lift (k := 3) hL (by norm_num) le_rfl) (h_arg_4523.2 x hx)
    · exact alg_111 (iterate_le_lift (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact alg_111 (iterate_le_lift (k := 1) hL (by norm_num) le_rfl)
        (exists_bihomogeneous_coordinates.1 (reconstruction_field X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc h_loc_7048 h_le_8654 a b hab
  have bounded_integral_weighted_coeff : ∀ f ∈ h_arg_11418, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have h_mem_2380 : ∀ f ∈ h_arg_12116, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have coordinate_height_bound_one : ∀ f ∈ h_arg_9210, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ h_arg_8462, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have h_loc_11508 : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => specialization_bound_of_alg_size z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc h_loc_7048
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_le_4055 : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [add_two_sq_le_window hG g'] : 1 ≤ G g')
      (iterate_le_lift (k := 1) hL (by norm_num) le_rfl)
  have h_le_8059 : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [log_abs_discr_nonneg_2 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := h_le_4055.trans h_le_8059
  have h_le_529 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (ht_nonneg_of_number_field _) h_le_4055) (h_loc_7048 j)
  obtain ⟨hψ, h_le_4739⟩ := hcon F z bounded_integral_weighted_coeff
  obtain ⟨a', b', hab'⟩ := compare F B (embedded_coordinate_family X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (der_108 aev_100 (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (der_108 X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => h_loc_11508 _ (h_loc_3583 β)) (fun β i => h_loc_11508 _ (hlo_105 β i))
    (fun v m hm hk β => by
      obtain ⟨e, eva_108, h1, h2⟩ := h_le_4739 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => eva_108 ((congrArg z.val h0).trans (place_val_zero z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have aev_102 : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_loc_7048 j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          scaled_affine_bound_of_product_bound h_le_8059 (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z coordinate_height_bound_one k k.2) aev_102
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := scaled_sum_bound_of_index_le h_le_8059 (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (subgroup_growth_subset h_arg_13639 h_arg_12833).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have bracket_quadratic_form_le : G (G g) * (1 + g) ≤ G^[3] g :=
      (add_mul_le_iterate (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans one_le_secondary_scale)).2.1
    have definable_formula_exists_arrays : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (add_mul_le_iterate (i := 3) hG (hi 3 (by norm_num)) bracket_quadratic_form_le).2.1
    have eva_104 : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (add_mul_le_iterate (i := 4) hG (hi 4 (by norm_num)) definable_formula_exists_arrays).1
    have definable_exists_finite_coefficient_data : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (add_mul_le_iterate (i := 5) hG (hg1.trans (hi 5 (by norm_num))) eva_104).2.1
    exact definable_exists_finite_coefficient_data.trans (iterate_le_lift hL (by norm_num) (by omega))
  have h_loc_1546 : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := mul_le_of_scaled_comparison (by linarith) (by positivity) (by linarith) h_loc_1546 hA
  have h_loc_16619 := half_product_le_of_error_bound hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ h_arg_12116, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := h_le_389 F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_le_529 j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_le_8654 l
        _ = card μ * J := by simp
    have h_loc_12657 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact affine_bound_of_two_summands (Nat.cast_nonneg _) hJ1 h1 h2 h3 h_loc_12657
  have size_le_theta_pow : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (add_mul_le_iterate (i := 4) hG
      (maj_100 hG le_rfl (by omega))
      (maj_100 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := iterate_le_lift hL (by norm_num) le_rfl
  have h_loc_22066 : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast size_le_theta_pow
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have integral_finset : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (add_mul_le_iterate (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have h_loc_10607 : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right h_loc_22066 (by linarith [log_abs_discr_nonneg_2 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right h_loc_22066 (ht_nonneg_of_number_field _)).trans (h_loc_7048 j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 integral_finset F (G^[4] g + g') r hd' hr1 z J h_mem_2380 h_loc_10607 hc1 hC
    a' b' h_loc_16619
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact arithmetic_tuple_bound_mono (iterate_le_lift hL (by norm_num) le_rfl) hrel

end w_arith.V.EffectiveForm_1.Field
