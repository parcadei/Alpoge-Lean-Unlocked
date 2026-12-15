import P.AddLePowAddSucc_M30141
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix Function

namespace BlockMatrixReindex

variable {K : Type} [Field K] {n k m : ℕ}

def fin_sum_equiv_of_eq (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def append_fin_of_eq {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((fin_sum_equiv_of_eq h).symm i)

theorem append_fin_of_eq_inl {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    append_fin_of_eq h f g (fin_sum_equiv_of_eq h (Sum.inl a)) = f a := by
  simp [append_fin_of_eq]

theorem append_fin_of_eq_inr {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    append_fin_of_eq h f g (fin_sum_equiv_of_eq h (Sum.inr a)) = g a := by
  simp [append_fin_of_eq]

theorem append_update_right {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    append_fin_of_eq h f (update g j x) = update (append_fin_of_eq h f g) (fin_sum_equiv_of_eq h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (fin_sum_equiv_of_eq h).surjective i
  rcases t with a | a
  · rw [append_fin_of_eq_inl, update_of_ne (by simp), append_fin_of_eq_inl]
  · rw [append_fin_of_eq_inr]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), append_fin_of_eq_inr]

theorem append_fin_injective {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (append_fin_of_eq h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (fin_sum_equiv_of_eq h).surjective i
  obtain ⟨y, rfl⟩ := (fin_sum_equiv_of_eq h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [append_fin_of_eq_inl, append_fin_of_eq_inr] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem not_injective_append_of_collision {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (append_fin_of_eq h f g) := fun hinj =>
  Sum.inl_ne_inr ((fin_sum_equiv_of_eq h).injective (hinj (by rw [append_fin_of_eq_inl, append_fin_of_eq_inr, hab])))

theorem det_eq_zero_of_not_injective (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, eva_108⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq eva_108 (by funext l; simp [hij])

theorem det_ne_zero_of_injective {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def complementary_minor_pairing (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (append_fin_of_eq h w v)).det

theorem det_append_update_row_right [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    complementary_minor_pairing h w (update v j x) =
      (updateRow (Matrix.of (append_fin_of_eq h w v)) (fin_sum_equiv_of_eq h (Sum.inr j)) x).det := by
  rw [complementary_minor_pairing, append_update_right]
  rfl

def partial_determinant (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := complementary_minor_pairing h w v
  map_update_add' v j x y := by
    rw [det_append_update_row_right, det_append_update_row_right, det_append_update_row_right, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [det_append_update_row_right, det_append_update_row_right, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j wed_100 hij := by
    refine det_zero_of_row_eq (i := fin_sum_equiv_of_eq h (Sum.inr i)) (j := fin_sum_equiv_of_eq h (Sum.inr j))
      (by simpa using hij) ?_
    show append_fin_of_eq h w v _ = append_fin_of_eq h w v _
    rw [append_fin_of_eq_inr, append_fin_of_eq_inr, wed_100]

theorem block_det_eq_det_append (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    complementary_minor_pairing h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ append_fin_of_eq h α β)).det := by
  unfold complementary_minor_pairing
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (fin_sum_equiv_of_eq h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, append_fin_of_eq_inl, append_fin_of_eq_inr]

theorem block_det_eq_zero_of_overlap (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    complementary_minor_pairing h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [block_det_eq_det_append]
  exact det_eq_zero_of_not_injective u (not_injective_append_of_collision h a b hab)

theorem block_det_of_disjoint_embeddings (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : complementary_minor_pairing h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [block_det_eq_det_append]
  exact det_ne_zero_of_injective hu (append_fin_injective h hα hβ hαβ)

theorem subset_index_injective {s : ℕ} (I : Fin (n.choose s)) : Injective (subset_index_embedding n s I) := by
  unfold subset_index_embedding
  exact (Finset.orderEmbOfFin _ _).injective

theorem range_subset_index_embedding {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (subset_index_embedding n s I) = ↑((subsets_equiv_fin_choose n s).symm I).1 := by
  unfold subset_index_embedding
  exact Finset.range_orderEmbOfFin _ _

theorem subset_eq_of_range_subset {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, subset_index_embedding n s I c ∈ Set.range (subset_index_embedding n s J)) : I = J := by
  have hsub : ((subsets_equiv_fin_choose n s).symm I).1 ⊆ ((subsets_equiv_fin_choose n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (subset_index_embedding n s I) := by
      rw [range_subset_index_embedding]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [range_subset_index_embedding] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((subsets_equiv_fin_choose n s).symm I).2, ((subsets_equiv_fin_choose n s).symm J).2])
  exact (subsets_equiv_fin_choose n s).symm.injective (Subtype.ext heq)

theorem exists_subset_embedding_perm_1 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = subset_index_embedding n m I (σ c) := by
  classical
  let S : integral_coordinate_index n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (subset_index_embedding n m (subsets_equiv_fin_choose n m S)) = Set.range b := by
    rw [range_subset_index_embedding, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, subset_index_embedding n m (subsets_equiv_fin_choose n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (subset_index_embedding n m (subsets_equiv_fin_choose n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ h_ne_zero_819 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← h_ne_zero_819 c, ← h_ne_zero_819 c', hcc])
  exact ⟨subsets_equiv_fin_choose n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (h_ne_zero_819 c).symm⟩

theorem plucker_coordinate_basis (I : Fin (n.choose m)) :
    plucker_coordinates (fun c => (Pi.single (subset_index_embedding n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases blo_104 : J = I
  · subst blo_104
    have h1 : (Matrix.of fun a b => (Pi.single (subset_index_embedding n m J b) (1 : K) : Fin n → K)
        (subset_index_embedding n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (subset_index_injective J).eq_iff, hab, Ne.symm hab]
    simp only [plucker_coordinates, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne blo_104]
    obtain ⟨c, hc⟩ : ∃ c, subset_index_embedding n m I c ∉ Set.range (subset_index_embedding n m J) := by
      by_contra hcon
      push Not at hcon
      exact blo_104 (subset_eq_of_range_subset hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def complementary_minor (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => complementary_minor_pairing h w fun a => Pi.single (subset_index_embedding n m J a) 1

def plucker_coordinate_form (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (subset_index_embedding n m I))

theorem plucker_coordinate_form_apply (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    plucker_coordinate_form I v = plucker_coordinates v I := by
  rw [plucker_coordinates, ← det_transpose]
  rfl

theorem sum_alternating_apply {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem dot_plucker_eq_matrix_pairing (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    complementary_minor h w ⬝ᵥ plucker_coordinates v = complementary_minor_pairing h w v := by
  classical
  have key : (∑ I, complementary_minor h w I • plucker_coordinate_form I) = partial_determinant h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := exists_subset_embedding_perm_1 hb
    have wed_100 : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (subset_index_embedding n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [wed_100, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sum_alternating_apply]
    simp only [AlternatingMap.smul_apply, plucker_coordinate_form_apply, plucker_coordinate_basis, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have wed_100 := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sum_alternating_apply, AlternatingMap.smul_apply, plucker_coordinate_form_apply, smul_eq_mul] at wed_100
  exact wed_100

def complement_subset_equiv (h : k + m = n) : integral_coordinate_index n m ≃ integral_coordinate_index n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def complementary_choose_equiv (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (subsets_equiv_fin_choose n m).symm.trans ((complement_subset_equiv h).trans (subsets_equiv_fin_choose n k))

theorem range_complement_embedding (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (subset_index_embedding n k (complementary_choose_equiv h J)) = (Set.range (subset_index_embedding n m J))ᶜ := by
  rw [range_subset_index_embedding, range_subset_index_embedding]
  simp [complementary_choose_equiv, complement_subset_equiv]

theorem complementary_minor_eq_signed_plucker (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ complementary_minor h w J = ε * plucker_coordinates w (complementary_choose_equiv h J) := by
  classical
  have hdisj : ∀ a b, subset_index_embedding n k (complementary_choose_equiv h J) a ≠ subset_index_embedding n m J b := by
    intro a b hab
    have h1 : subset_index_embedding n k (complementary_choose_equiv h J) a ∈ (Set.range (subset_index_embedding n m J))ᶜ := by
      rw [← range_complement_embedding h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (append_fin_of_eq h (subset_index_embedding n k (complementary_choose_equiv h J)) (subset_index_embedding n m J)) :=
    append_fin_injective h (subset_index_injective _) (subset_index_injective _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (append_fin_of_eq h w fun a => Pi.single (subset_index_embedding n m J a) 1)
  have h_loc_11788 : (M.submatrix id τ).submatrix (fin_sum_equiv_of_eq h) (fin_sum_equiv_of_eq h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (subset_index_embedding n k (complementary_choose_equiv h J) b))
        (Matrix.of fun a b => w a (subset_index_embedding n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, append_fin_of_eq_inl]
    · simp [M, τ, append_fin_of_eq_inl, append_fin_of_eq_inr]
    · simp [M, τ, append_fin_of_eq_inl, append_fin_of_eq_inr, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, append_fin_of_eq_inr]
      · simp [M, τ, append_fin_of_eq_inr, Pi.single_apply, (subset_index_injective J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have dif_105 : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = plucker_coordinates w (complementary_choose_equiv h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (fin_sum_equiv_of_eq h), h_loc_11788, det_fromBlocks_zero₂₁,
      det_one, mul_one, plucker_coordinates, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← dif_105, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem affine_height_signed_perm {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affineHeight_1 (fun i => ε i * x (c i)) = affineHeight_1 x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm_1 w (fun i => ε i * x (c i)) = infiniteNorm_1 w x := by
    intro w
    unfold infiniteNorm_1
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finite_place_vector_value v (fun i => ε i * x (c i)) = finite_place_vector_value v x := by
    intro v
    unfold finite_place_vector_value
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affineHeight_1, relativeLogHeight_1, h1, h2]

end Height

theorem card_fin_ge (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have is_unit_of_matrix_base_change : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, is_unit_of_matrix_base_change, Nat.card_Ico]

theorem linear_independent_plucker_rows (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : integral_coordinate_index n m => plucker_coordinates fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => complementary_minor h (fun a => u ((complement_subset_equiv h S).1.orderEmbOfFin
    (complement_subset_equiv h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, dot_plucker_eq_matrix_pairing,
    smul_eq_mul] at hφ
  have h_mem_621 : ∀ x, x ∈ (complement_subset_equiv h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (block_det_of_disjoint_embeddings h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (h_mem_621 _).mp
      (Finset.orderEmbOfFin_mem (complement_subset_equiv h S).1 (complement_subset_equiv h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have mem_base_of_mem_dvr_localizations : t ∈ Set.range ((complement_subset_equiv h S).1.orderEmbOfFin (complement_subset_equiv h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((h_mem_621 t).mpr htS)
    have height_pair_one : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := mem_base_of_mem_dvr_localizations
    obtain ⟨b, hb⟩ := height_pair_one
    rw [block_det_eq_zero_of_overlap h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end BlockMatrixReindex

open BlockMatrixReindex in
theorem absolute_height_hypothesis_holds : absolute_value_extension_condition_3 := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : integral_coordinate_index n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, card_fin_ge n k⟩, rfl⟩
  let P : Finset (integral_coordinate_index n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ blo_104
      rw [blo_104, hJ₀, Finset.mem_filter] at hi
      omega
    · intro eva_108
      by_contra hcon
      push Not at hcon
      refine eva_108 (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have h_loc_14297 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨complementary_minor h (first_rows u k hk.le),
    fun c => plucker_coordinates fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have eva_108 := block_det_of_disjoint_embeddings h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply eva_108
    have hd := dot_plucker_eq_matrix_pairing h (first_rows u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using complementary_minor_eq_signed_plucker h (first_rows u k hk.le)
    rw [show complementary_minor h (first_rows u k hk.le) =
      fun J => ε J * plucker_coordinates (first_rows u k hk.le) (complementary_choose_equiv h J) from funext hξ]
    exact affine_height_signed_perm (complementary_choose_equiv h) ε hε _
  ·
    exact (linear_independent_plucker_rows h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (dot_plucker_eq_matrix_pairing h _ _).trans ?_
    obtain ⟨i, h_loc_702, hik⟩ := h_loc_14297 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr h_loc_702
    obtain ⟨b, hb⟩ := hi
    exact block_det_eq_zero_of_overlap h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, h_loc_14297 c, rfl⟩

end ExplicitBounds_1.EffectiveSubspace_1
