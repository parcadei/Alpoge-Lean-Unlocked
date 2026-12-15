import P.DistLeOfRareResidueError_M67198

open scoped Kronecker
noncomputable section
namespace w_arith.AllDegreesForm_1.number_field_prime_condition_33
open Ari_102 Matrix

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def basis_image_matrix (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def UniformTestBounds (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem map_add_le_sup {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [witt_action_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_smul_le {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem uniform_test_bounds_one [DecidableEq n] (X : M.Sub (ι × n)) : UniformTestBounds X 1 := by
  rw [UniformTestBounds, one_kronecker_one, int_102.Sub.map_one_1]

theorem UniformTestBounds.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : UniformTestBounds X T) (h' : UniformTestBounds X T') :
    UniformTestBounds X (T + T') := by
  rw [UniformTestBounds, kronecker_add]
  exact (map_add_le_sup _ _ X).trans (sup_le h h')

theorem UniformTestBounds.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : UniformTestBounds X T) (s : K) : UniformTestBounds X (s • T) := by
  rw [UniformTestBounds, kronecker_smul]
  exact (map_smul_le s _ X).trans h

theorem kronecker_one_mul {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem UniformTestBounds.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : UniformTestBounds X T) (h' : UniformTestBounds X T') :
    UniformTestBounds X (T * T') := by
  rw [UniformTestBounds, kronecker_one_mul, ← int_102.Sub.ring_map_comp_compatible]
  exact (int_102.Sub.map_monomial_1 _ h').trans h

section eigenspace_rank_and_decomposition_laws
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem intertwines_identity [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem intertwines_diagonal_mul {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem intertwines_diagonal_add {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem diagonal_intertwine_smul (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end eigenspace_rank_and_decomposition_laws

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem exists_bounded_separating_integer [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, UniformTestBounds X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, UniformTestBounds X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, UniformTestBounds X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, uniform_test_bounds_one X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_loc_10553⟩ := ih
      have h1 := intertwines_diagonal_add V (hχ (c i j)) (diagonal_intertwine_smul V (-χ j (c i j)) (intertwines_identity V))
      have h2 := intertwines_diagonal_mul V (diagonal_intertwine_smul V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_loc_10553
      refine ⟨_, (((hX _).add ((uniform_test_bounds_one X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_loc_10553⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_loc_10553.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have eva_108 := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ eva_108
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem kronecker_identity_action_apply (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arithmeticAction_1 M.W (basis_image_matrix ι (V i)) x k := by
  simp only [binary_map_apply_eq_sum, kroneckerMap_apply, basis_image_matrix, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem basis_image_matrix_smul (s : K) (v : n → K) : basis_image_matrix ι (fun l => s * v l) = s • basis_image_matrix ι v := by
  ext k p
  simp only [basis_image_matrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_kronecker_identity_eq_weighted_product [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, UniformTestBounds X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = int_102.Sub.wei_100 fun i => X.map (basis_image_matrix ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine int_102.Sub.mem_weighted_product_iff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (kronecker_identity_action_apply V x k i).symm
  · intro z hz
    have hz' := fun i => int_102.Sub.mem_weighted_product_iff.1 hz i
    choose y hy hyz using hz'
    choose D hD h_loc_10553 using exists_bounded_separating_integer ρ V χ c X hX hχ hc
    refine ⟨∑ i, arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arithmeticAction_1 M.W (basis_image_matrix ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← matrix_mul_action_eq_comp_apply, ← kronecker_one_mul, h_loc_10553 i, kronecker_identity_action_apply, row, basis_image_matrix_smul, matrix_action_smul, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem rank_kronecker_map_eq_sum [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, UniformTestBounds X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, Fin_101.eta_100 (X.map (basis_image_matrix ι (V i))) := by
  rw [map_kronecker_identity_eq_weighted_product ρ V χ c X hX hχ hc, Fin_101.product_dimension_eq_sum]

theorem rank_kronecker_map_le (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (h_le_5470 : UniformTestBounds X A) :
    Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ Fin_101.eta_100 X := by
  have h := Fin_101.weight_eq_map_add_inf_ker ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ int_102.Sub.exi_108 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_le_5470 (int_102.Sub.map_le_iff_le_comap_2.1 ?_)
    rw [int_102.Sub.ring_map_comp_compatible, ← kronecker_one_mul, hA, kronecker_zero, int_102.Sub.map_zero_matrix]
  linarith [Fin_101.subspace_measure_strict_mono.monotone hle]

theorem rank_kronecker_map_mono {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, kronecker_one_mul, ← int_102.Sub.ring_map_comp_compatible]
  exact Fin_101.map_size_le _ _

end w_arith.AllDegreesForm_1.number_field_prime_condition_33
