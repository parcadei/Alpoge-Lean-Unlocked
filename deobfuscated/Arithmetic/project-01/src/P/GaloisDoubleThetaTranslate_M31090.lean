import P.WeightedIrreducibilityBounds_M10298
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.IndexedMatrixModules
open Module Matrix

variable {ι T : Type}

theorem paired_matrix_images_mul (s : Q ≃+* Q) (e : ℕ) (u u' : ι → Q) :
    compare_compatible_matrix_images e (exists_ring_model_of_product_independence u (s ∘ u')) = fun W => compare_compatible_matrix_images e u (Prod.fst ∘ W) * s (compare_compatible_matrix_images e u' (Prod.snd ∘ W)) := by
  funext W
  simp only [compare_compatible_matrix_images, exists_ring_model_of_product_independence, Function.comp_apply, map_prod, Finset.prod_mul_distrib]

theorem paired_matrix_images_apply (x : T → ι → Q) (s : Q ≃+* Q) (e : ℕ) (p : T × T) :
    compare_compatible_matrix_images e (indexed_univariate_polynomial x s p) = fun W => compare_compatible_matrix_images e (x p.1) (Prod.fst ∘ W) * s (compare_compatible_matrix_images e (x p.2) (Prod.snd ∘ W)) :=
  paired_matrix_images_mul s e (x p.1) (x p.2)

def scaled_matrix_intertwining (ι : Type) : ((Fin 2 → ι) × (Fin 2 → ι)) × ((Fin 2 → ι) × (Fin 2 → ι)) ≃
    (Fin 2 → ι × ι) × (Fin 2 → ι × ι) where
  toFun v := (fun i => (v.1.1 i, v.2.1 i), fun i => (v.1.2 i, v.2.2 i))
  invFun W := ((Prod.fst ∘ W.1, Prod.fst ∘ W.2), (Prod.snd ∘ W.1, Prod.snd ∘ W.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_map_products_factor [Fintype ι] (s : Q ≃+* Q) (F G : (Fin 2 → ι) × (Fin 2 → ι) → Q) :
    (∑ V, F V) * s (∑ V, G V) = ∑ W : (Fin 2 → ι × ι) × (Fin 2 → ι × ι),
      F (Prod.fst ∘ W.1, Prod.fst ∘ W.2) * s (G (Prod.snd ∘ W.1, Prod.snd ∘ W.2)) := by
  rw [map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (scaled_matrix_intertwining ι) _ _ (fun _ => rfl)

def galois_double_theta_translate [Fintype ι] (L : AdicLiftingConditions ι) (s : Q ≃+* Q) : AdicLiftingConditions (ι × ι) :=
  Matrix.of fun k W => L (k.1.1, k.2.1) (Prod.fst ∘ W.1, Prod.fst ∘ W.2) *
    s (L (k.1.2, k.2.2) (Prod.snd ∘ W.1, Prod.snd ∘ W.2))

theorem theta_level_cross_product [Fintype ι] (L : AdicLiftingConditions ι) (s : Q ≃+* Q) (u u' w w' : ι → Q) (k : (ι × ι) × (ι × ι)) :
    exists_computable_theta_level (galois_double_theta_translate L s) (exists_ring_model_of_product_independence u (s ∘ u')) (exists_ring_model_of_product_independence w (s ∘ w')) k =
      exists_computable_theta_level L u w (k.1.1, k.2.1) * s (exists_computable_theta_level L u' w' (k.1.2, k.2.2)) := by
  simp only [exists_computable_theta_level, paired_matrix_images_mul]
  simp only [Matrix.mulVec, dotProduct, galois_double_theta_translate, Matrix.of_apply, exists_ring_model_of_product_independence]
  rw [sum_map_products_factor]
  refine Fintype.sum_congr _ _ (fun W => ?_)
  simp only [map_mul]
  ring

theorem theta_translate_frame_relation [Fintype ι] [AddCommGroup T] (x : T → ι → Q) (L : AdicLiftingConditions ι) (s : Q ≃+* Q)
    (h : HomogeneousAdditionLaw x L) : HomogeneousAdditionLaw (indexed_univariate_polynomial x s) (galois_double_theta_translate L s) where
  ne p := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (h.ne p.2)
    have h1 := congrFun h0 (i, j)
    simp only [indexed_univariate_polynomial, exists_ring_model_of_product_independence, Function.comp_apply, Pi.zero_apply] at h1 hi hj
    exact mul_ne_zero hi ((map_ne_zero s).2 hj) h1
  add p q := by
    obtain ⟨c₁, hc₁, e₁⟩ := h.add p.1 q.1
    obtain ⟨c₂, hc₂, e₂⟩ := h.add p.2 q.2
    refine ⟨c₁ * s c₂, mul_ne_zero hc₁ ((map_ne_zero s).2 hc₂), ?_⟩
    funext k
    simp only [indexed_univariate_polynomial]
    rw [theta_level_cross_product, e₁, e₂]
    simp only [Pi.smul_apply, smul_eq_mul, exists_ring_model_of_product_independence, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, map_mul]
    ring

def sum_vanishes_iff_on_uniqueness_sets (s : Q ≃+* Q) (f g : T → Q) : T × T → Q := fun z => f z.1 * s (g z.2)

theorem pair_mem_span_image (s : Q ≃+* Q) (A : Set (T → Q)) {f g : T → Q}
    (hf : f ∈ Submodule.span Q A) (hg : g ∈ Submodule.span Q A) :
    sum_vanishes_iff_on_uniqueness_sets s f g ∈ Submodule.span Q (Set.image2 (sum_vanishes_iff_on_uniqueness_sets s) A A) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
    | zero =>
      have e : sum_vanishes_iff_on_uniqueness_sets s f (0 : T → Q) = 0 := by
        funext z; simp only [sum_vanishes_iff_on_uniqueness_sets, Pi.zero_apply, map_zero, mul_zero]
      rw [e]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      have e : sum_vanishes_iff_on_uniqueness_sets s f (g₁ + g₂) = sum_vanishes_iff_on_uniqueness_sets s f g₁ + sum_vanishes_iff_on_uniqueness_sets s f g₂ := by
        funext z; simp only [sum_vanishes_iff_on_uniqueness_sets, Pi.add_apply, map_add]; ring
      rw [e]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ h =>
      have e : sum_vanishes_iff_on_uniqueness_sets s f (c • g) = s c • sum_vanishes_iff_on_uniqueness_sets s f g := by
        funext z; simp only [sum_vanishes_iff_on_uniqueness_sets, Pi.smul_apply, smul_eq_mul, map_mul]; ring
      rw [e]; exact Submodule.smul_mem _ _ h
  | zero =>
    have e : sum_vanishes_iff_on_uniqueness_sets s (0 : T → Q) g = 0 := by
      funext z; simp only [sum_vanishes_iff_on_uniqueness_sets, Pi.zero_apply, zero_mul]
    rw [e]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ =>
    have e : sum_vanishes_iff_on_uniqueness_sets s (f₁ + f₂) g = sum_vanishes_iff_on_uniqueness_sets s f₁ g + sum_vanishes_iff_on_uniqueness_sets s f₂ g := by
      funext z; simp only [sum_vanishes_iff_on_uniqueness_sets, Pi.add_apply]; ring
    rw [e]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    have e : sum_vanishes_iff_on_uniqueness_sets s (c • f) g = c • sum_vanishes_iff_on_uniqueness_sets s f g := by
      funext z; simp only [sum_vanishes_iff_on_uniqueness_sets, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ h

theorem span_image_pair_eq (s : Q ≃+* Q) {A B : Set (T → Q)} (h : Submodule.span Q A = Submodule.span Q B) :
    Submodule.span Q (Set.image2 (sum_vanishes_iff_on_uniqueness_sets s) A A) = Submodule.span Q (Set.image2 (sum_vanishes_iff_on_uniqueness_sets s) B B) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨f, hf, g, hg, rfl⟩
  · exact pair_mem_span_image s B (by rw [← h]; exact Submodule.subset_span hf) (by rw [← h]; exact Submodule.subset_span hg)
  · exact pair_mem_span_image s A (by rw [h]; exact Submodule.subset_span hf) (by rw [h]; exact Submodule.subset_span hg)

theorem range_eq_image_of_joint_surjection {I K α γ : Type} (gy : I → γ) (exists_uniform_factorial_threshold : K → α) (F : α → α → γ) (p q : I → K)
    (h : ∀ J, gy J = F (exists_uniform_factorial_threshold (p J)) (exists_uniform_factorial_threshold (q J))) (hs : ∀ k₁ k₂, ∃ J, p J = k₁ ∧ q J = k₂) :
    Set.range gy = Set.image2 F (Set.range exists_uniform_factorial_threshold) (Set.range exists_uniform_factorial_threshold) := by
  ext y; constructor
  · rintro ⟨J, rfl⟩; exact ⟨_, ⟨p J, rfl⟩, _, ⟨q J, rfl⟩, (h J).symm⟩
  · rintro ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    obtain ⟨J, h₁, h₂⟩ := hs k₁ k₂
    exact ⟨J, by rw [h, h₁, h₂]⟩

theorem frame_kernel_comparison_of_span [AddCommGroup T] (x : T → ι → Q) (s : Q ≃+* Q) (C : ℕ) (h : frame_kernel_comparison x C) :
    frame_kernel_comparison (indexed_univariate_polynomial x s) C := by
  intro ν a b hb
  obtain ⟨c, hc, hlo_136⟩ := h ν a b hb
  refine ⟨fun z => c z.1 * s (c z.2), fun z => mul_ne_zero (hc _) ((map_ne_zero s).2 (hc _)), ?_⟩
  have e1 : Set.range (fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (indexed_univariate_polynomial x s) (2 ^ ν) a b z J) =
      Set.image2 (sum_vanishes_iff_on_uniqueness_sets s) (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J)
        (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J) := by
    refine range_eq_image_of_joint_surjection _ _ _ (fun J => (Prod.fst ∘ J.1, Prod.fst ∘ J.2)) (fun J => (Prod.snd ∘ J.1, Prod.snd ∘ J.2))
      (fun J => ?_) (fun k₁ k₂ => ⟨(fun i => (k₁.1 i, k₂.1 i), fun i => (k₁.2 i, k₂.2 i)), rfl, rfl⟩)
    funext z
    simp only [sum_vanishes_iff_on_uniqueness_sets, row, paired_matrix_images_apply]
    simp only [exists_ring_model_of_product_independence, Prod.smul_fst, Prod.smul_snd, map_mul]
    ring
  have e2 : Set.range (fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) => compare_compatible_matrix_images (a * 4 ^ ν + b) (indexed_univariate_polynomial x s z) w) =
      Set.image2 (sum_vanishes_iff_on_uniqueness_sets s) (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => compare_compatible_matrix_images (a * 4 ^ ν + b) (x z) w)
        (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => compare_compatible_matrix_images (a * 4 ^ ν + b) (x z) w) := by
    refine range_eq_image_of_joint_surjection _ _ _ (fun w => Prod.fst ∘ w) (fun w => Prod.snd ∘ w)
      (fun w => ?_) (fun k₁ k₂ => ⟨fun i => (k₁ i, k₂ i), rfl, rfl⟩)
    funext z
    simp only [sum_vanishes_iff_on_uniqueness_sets, paired_matrix_images_apply]
  show Submodule.span Q (Set.range fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (indexed_univariate_polynomial x s) (2 ^ ν) a b z J) =
      Submodule.span Q (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) =>
        compare_compatible_matrix_images (a * 4 ^ ν + b) (indexed_univariate_polynomial x s z) w)
  rw [e1, e2]
  exact span_image_pair_eq s hlo_136

end CanonicalHeights_1.P.IndexedMatrixModules

theorem CanonicalHeights_1.P.exists_ring_model_of_product_independence : CanonicalHeights_1.prime_arithmetic_condition := by
  intro ι T _ _ x L s hc
  exact ⟨⟨_, CanonicalHeights_1.P.IndexedMatrixModules.theta_translate_frame_relation x L s hc⟩, fun C h => CanonicalHeights_1.P.IndexedMatrixModules.frame_kernel_comparison_of_span x s C h⟩
