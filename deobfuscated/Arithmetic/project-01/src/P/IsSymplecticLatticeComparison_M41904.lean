import P.AuxiliaryPairingSkew_M47108
import P.AlgebraicIndependentOfAdjoinEqTop_M80026
import P.ProjCompSmulAdd_M88826

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A B C : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev algebraic_valuation_subring (n : Type) : Type := Σ _ : Fin 8, n

def IsTraceDualFrame (L : AddSubgroup (auxiliary_index_type n)) (a : auxiliary_index_type n) : Prop := ∀ b ∈ L, ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z

structure IsSymplecticLatticeComparison (L : AddSubgroup (auxiliary_index_type n)) (T : auxiliary_index_type (algebraic_valuation_subring n) ≃ₗ[ℚ] auxiliary_index_type (algebraic_valuation_subring n)) (l : ℕ) : Prop where
  sp : ∀ a b, auxiliary_polynomial_substitution_1 (T a) (T b) = auxiliary_polynomial_substitution_1 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, proj_comp_smul_add i (T a) ∈ L) → a ∈ NondegenerateAdjointRepresentation _
  up : ∀ a ∈ NondegenerateAdjointRepresentation _, ∀ i, l • proj_comp_smul_add i (T a) ∈ L
  keep : ∀ y : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n, (∀ a ∈ L, y a ∈ L) → (∀ a, IsTraceDualFrame L a → IsTraceDualFrame L (y a)) →
    ∀ a ∈ NondegenerateAdjointRepresentation _, T.symm (sigma_linear_map (fun _ : Fin 8 => y) (T a)) ∈ NondegenerateAdjointRepresentation _

def rational_add_subgroup : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def coordinate_subgroup (L : AddSubgroup (auxiliary_index_type n)) : AddSubgroup (auxiliary_index_type n) where
  carrier := {a | ∀ b ∈ L, polynomial_index_pairing n a b ∈ rational_add_subgroup}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def four_matrix_action (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → auxiliary_index_type n) →ₗ[ℚ] Fin 4 → auxiliary_index_type n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def four_tuple_pairing : (Fin 4 → auxiliary_index_type n) →ₗ[ℚ] (Fin 4 → auxiliary_index_type n) →ₗ[ℚ] ℚ :=
  ∑ i, (polynomial_index_pairing n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (auxiliary_index_type n)} {u v : Fin 4 → auxiliary_index_type n}

theorem four_matrix_action_apply (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → auxiliary_index_type n) (i) :
    four_matrix_action A u i = ∑ j, A i j • u j := by
  simp [four_matrix_action]

theorem four_tuple_pairing_eq_sum (u v : Fin 4 → auxiliary_index_type n) : four_tuple_pairing u v = ∑ i, polynomial_index_pairing n (u i) (v i) := by
  simp [four_tuple_pairing]

theorem four_tuple_pairing_skew (u v : Fin 4 → auxiliary_index_type n) : four_tuple_pairing u v = -four_tuple_pairing v u := by
  rw [four_tuple_pairing_eq_sum, four_tuple_pairing_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => pairing_skew_symmetric _ _

theorem pairing_matrix_action_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → auxiliary_index_type n) :
    four_tuple_pairing u (four_matrix_action A v) = four_tuple_pairing (four_matrix_action Aᵀ u) v := by
  simp only [four_tuple_pairing_eq_sum, four_matrix_action_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem matrix_action_comp_eq_smul {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → auxiliary_index_type n) : four_matrix_action A (four_matrix_action A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [four_matrix_action_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem four_matrix_action_mem (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : four_matrix_action A u i ∈ G :=
  four_matrix_action_apply A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem pairing_mem_of_mem_dual (h : ∀ i, u i ∈ coordinate_subgroup G) (h' : ∀ i, v i ∈ G) : four_tuple_pairing u v ∈ rational_add_subgroup :=
  four_tuple_pairing_eq_sum u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem four_tuple_pairing_mem_integers (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ coordinate_subgroup G) : four_tuple_pairing u v ∈ rational_add_subgroup :=
  four_tuple_pairing_skew u v ▸ neg_mem (pairing_mem_of_mem_dual h' h)

theorem mem_dual_of_pairing_mem (h : ∀ v : Fin 4 → auxiliary_index_type n, (∀ i, v i ∈ G) → four_tuple_pairing u v ∈ rational_add_subgroup) (i) : u i ∈ coordinate_subgroup G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [four_tuple_pairing_eq_sum, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem multiple_mem_adjoint_representation {m : ℕ} (k : ∀ a ∈ NondegenerateAdjointRepresentation n, m • a ∈ G) {a : auxiliary_index_type n} (h : a ∈ coordinate_subgroup G) : m • a ∈ NondegenerateAdjointRepresentation n :=
  mem_adjoint_representation_of_integral_pairing fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [auxiliary_substitution_eq_1, map_nsmul]
    exact this

theorem mem_of_mem_double_dual (h : G ≤ NondegenerateAdjointRepresentation n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ NondegenerateAdjointRepresentation n, m • a ∈ G) {x : auxiliary_index_type n}
    (q : x ∈ coordinate_subgroup (coordinate_subgroup G)) : x ∈ G := by
  have c : ∀ y : auxiliary_index_type n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := exists_integral_auxiliary_substitution m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact mem_adjoint_representation_of_integral_pairing fun b p => q b fun a r => exists_integer_pairing p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [auxiliary_substitution_eq_1, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [auxiliary_substitution_eq_1, map_smul]
      exact this
  exact c x ▸ this

theorem orthogonal_matrix_coordinate_criterion (h : G ≤ NondegenerateAdjointRepresentation n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ NondegenerateAdjointRepresentation n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → auxiliary_index_type n) :
    ((∀ i, u i ∈ coordinate_subgroup G) ∧ ∀ i, (v - four_matrix_action A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → auxiliary_index_type n,
      (∀ i, u' i ∈ coordinate_subgroup G) → (∀ i, (v' - four_matrix_action A u') i ∈ G) → four_tuple_pairing u u' + four_tuple_pairing v v' ∈ rational_add_subgroup := by
  have le : G ≤ coordinate_subgroup G := fun a p b q => exists_integer_pairing (h p) (h q)
  have iso : ∀ u v : Fin 4 → auxiliary_index_type n, (∀ i, u i ∈ coordinate_subgroup G) → (∀ i, (v - four_matrix_action A u) i ∈ G) →
      ∀ u' v' : Fin 4 → auxiliary_index_type n, (∀ i, u' i ∈ coordinate_subgroup G) → (∀ i, (v' - four_matrix_action A u') i ∈ G) →
        four_tuple_pairing u u' + four_tuple_pairing v v' ∈ rational_add_subgroup := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = four_matrix_action A u + w := ⟨v - four_matrix_action A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = four_matrix_action A u' + w' := ⟨v' - four_matrix_action A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : four_tuple_pairing (m • u) (m • u') ∈ rational_add_subgroup :=
      four_tuple_pairing_eq_sum (m • u) (m • u') ▸ sum_mem fun i _ => exists_integer_pairing (multiple_mem_adjoint_representation k (p i)) (multiple_mem_adjoint_representation k (p' i))
    have b₂ := pairing_mem_of_mem_dual (four_matrix_action_mem A p) q'
    have b₃ := four_tuple_pairing_mem_integers q (four_matrix_action_mem A p')
    have b₄ := pairing_mem_of_mem_dual (fun i => le (q i)) q'
    have h_loc_19190 : four_tuple_pairing (four_matrix_action A u) (four_matrix_action A u') = s * four_tuple_pairing u u' := by
      rw [pairing_matrix_action_transpose, matrix_action_comp_eq_smul a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_loc_19190]
    simp only [nsmul_eq_mul]
    linear_combination four_tuple_pairing u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := mem_dual_of_pairing_mem (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (four_matrix_action_mem A q i)
  have complex_coordinate_components := mem_dual_of_pairing_mem (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i, (v - four_matrix_action A u) i ∈ coordinate_subgroup G := fun i => sub_mem (complex_coordinate_components i) (four_matrix_action_mem A pu i)
  have pt := mem_dual_of_pairing_mem (u := four_matrix_action Aᵀ (v - four_matrix_action A u)) (G := coordinate_subgroup G) fun x q => by
    have z : ∀ y : Fin 4 → auxiliary_index_type n, ∀ i, (four_matrix_action A y - four_matrix_action A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, pairing_matrix_action_transpose] at this
  have := four_matrix_action_mem A (fun i => mem_of_mem_double_dual h m0 k (pt i)) i
  rw [matrix_action_comp_eq_smul a₁] at this
  have := sub_mem (k _ (multiple_mem_adjoint_representation k (exists_uniform_valuation_bound_of_is_algebraic i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem exists_scaled_orthogonal_matrix {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end finite_place_sum.ControlledFiberMap

end
