import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.is_nonsingular_modulo
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem pow_representation_eq_block_diagonal (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem theta_power_block_diagonal (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : TorsionPoints_1.compatible_residues →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints_1.compatible_residues.subtype

theorem prime_power_sum_eq_sum_components (n : ℕ+) {κ μ : Type} (u : Matrix κ μ TorsionPoints_1.compatible_residues) : TorsionPoints_1.pow_100 n u = u.map (ev n) := rfl

theorem reduce_matrix_mul_1 (n : ℕ+) (a b : Matrix ι ι TorsionPoints_1.compatible_residues) : TorsionPoints_1.pow_100 n (a * b) = TorsionPoints_1.pow_100 n a * TorsionPoints_1.pow_100 n b := by
  rw [prime_power_sum_eq_sum_components, prime_power_sum_eq_sum_components, prime_power_sum_eq_sum_components, Matrix.map_mul]

theorem exists_derivative_multiple_lt_degree (n : ℕ+) : TorsionPoints_1.pow_100 n (1 : Matrix ι ι TorsionPoints_1.compatible_residues) = 1 := by
  rw [prime_power_sum_eq_sum_components, Matrix.map_one _ (map_zero _) (map_one _)]

theorem different_block_diagonal (n : ℕ+) (a : Matrix ι ι TorsionPoints_1.compatible_residues) :
    TorsionPoints_1.pow_100 n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => TorsionPoints_1.pow_100 n a := by
  rw [prime_power_sum_eq_sum_components, prime_power_sum_eq_sum_components, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem block_right_mul_submatrix (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem block_left_mul_submatrix (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem block_mem_torsion_hom (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ TorsionPoints_1.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ TorsionPoints_1.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [theta_power_block_diagonal, block_right_mul_submatrix, block_left_mul_submatrix] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [pow_representation_eq_block_diagonal, block_right_mul_submatrix, block_left_mul_submatrix] at h
    exact h

theorem commute_local_parameter_pow (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ TorsionPoints_1.Hom L L ⊤, φ * TorsionPoints_1.local_parameter (ZMod n) u = TorsionPoints_1.local_parameter (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ TorsionPoints_1.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * TorsionPoints_1.local_parameter (ZMod n) u =
      TorsionPoints_1.local_parameter (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (block_mem_torsion_hom L hu k k')) i) i'
  have e1 := congrFun (congrFun (block_left_mul_submatrix (TorsionPoints_1.local_parameter (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (block_right_mul_submatrix (TorsionPoints_1.local_parameter (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def homogeneous_eval_ne_zero_and_place (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pair_matrix_apply (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : homogeneous_eval_ne_zero_and_place n p i k = p (i, k) := rfl

theorem block_diagonal_mul_coordinates (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    homogeneous_eval_ne_zero_and_place n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * homogeneous_eval_ne_zero_and_place n p := by
  ext i k
  simp [pair_matrix_apply, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem filtration_eq_three_step (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem mul_list_sum_map (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, homogeneous_eval_ne_zero_and_place n p = (l.map fun s => TorsionPoints_1.pow_100 n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, filtration_eq_three_step]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem trace_span_of_paired_scalars (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) (n : ℕ+) : TorsionPoints_1.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [pow_representation_eq_block_diagonal, different_block_diagonal, block_diagonal_mul_coordinates, hl, mul_list_sum_map, List.map_map]
  simp [Function.comp_def, map_mul, reduce_matrix_mul_1]

theorem prime_specialization_of_uniformizer (L : TorsionPoints_1.DerivationEmbeddingInvariance Γ ι) (X : ℕ) (h : TorsionPoints_1.Sub (L.pow ι) X) : TorsionPoints_1.labelled_configuration_relation L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (trace_span_of_paired_scalars L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : homogeneous_eval_ne_zero_and_place n v = 1 := by ext i k; rfl
  have wed_100 : v ∈ S L n := ⟨[1], by rw [hv1]; simp [exists_derivative_multiple_lt_degree]⟩
  obtain ⟨q, hq⟩ := h2 v wed_100
  have hc := commute_local_parameter_pow L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, block_diagonal_mul_coordinates, hv1, mul_one]

end TorsionPoints_1.P.is_nonsingular_modulo

theorem TorsionPoints_1.P.prime_degree_bounds_map_cast_int_matrix : TorsionPoints_1.is_nonsingular_modulo := by
  intro Γ ι _ _ _ L X h
  exact TorsionPoints_1.P.is_nonsingular_modulo.prime_specialization_of_uniformizer L X h
