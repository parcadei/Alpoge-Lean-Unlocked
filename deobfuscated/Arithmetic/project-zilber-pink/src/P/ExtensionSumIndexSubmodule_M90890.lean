module
public import P.PadicComplexValuation_M73159
public import P.DomainMul_M02695
public import P.RelNeTopOfGenericFiberwise_M88228
public import P.ImageTopEqPower_M50779
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace GaloisDescent_2

theorem map_sum_eq_sup {R : Type} [CommRing R] {M : int_102.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.sum_index_submodule B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [weighted_tuple_condition.sum_index_submodule_eq_sup, int_102.Sub.subspace_correspondence_map_sup, int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem to_field_matrix_eq {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (toPol_101 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem prime_local_discrepancy_comparison {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : Fin_101.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.prime_local_discrepancy S S' = B.local_component_lifting (toPol_101 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.sum_index_submodule S') := by
  unfold PrimeIdealModel.prime_local_discrepancy PrimeIdealModel.local_component_lifting PrimeIdealModel.frobenius_descent_of_stable
  rw [to_field_matrix_eq, map_sum_eq_sup, B.prime_comparison_eq, B.iso_map, OrderIso.apply_symm_apply,
    map_sum_eq_sup]

theorem equiv_matrix_mul_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    reindexing_matrix ℚ f * reindexing_matrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section EquivariantDomainMap
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem inl_matrix_reindex : derivation_frame_base_change b (complexity_select_option L (Sum.inl : κ → κ ⊕ κ')) =
    complexity_select_option ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply]
    · simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix]
  · intro x _ hx
    simp [complexity_select_option, hx]
  · simp

theorem inr_matrix_reindex : derivation_frame_base_change b (complexity_select_option L (Sum.inr : κ' → κ ⊕ κ')) =
    complexity_select_option ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply]
  · intro x _ hx
    simp [complexity_select_option, hx]
  · simp

end EquivariantDomainMap

theorem base_change_from_cols_one {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    derivation_frame_base_change ω (toPol_101 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [derivation_frame_base_change, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [derivation_frame_base_change, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [derivation_frame_base_change, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [derivation_frame_base_change, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem extension_sum_index_submodule (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_index_submodule S') =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib κ κ' h.D).symm (DenseRationalPlaceSystem.is_big_o_finset_sum (h.e κ S) (h.e κ' S')) := by
  dsimp only [DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes, DenseRationalPlaceSystem.is_big_o_finset_sum]
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (s := reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    int_102.Sub.sum_index_submodule_eq_inf, int_102.Sub.sum_index_submodule_eq_inf, map_inf, h.matrix_subspace_compatibility, h.matrix_subspace_compatibility, int_102.Sub.comap_inf_1, int_102.Sub.matrix_pullback_comp,
    int_102.Sub.matrix_pullback_comp, inl_matrix_reindex, inr_matrix_reindex]

theorem map_coordinate_identity {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((toPol_101 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem prime_local_discrepancy_ne_top (h : MaskedCoefficientBounds L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') (p : PadicComplexValuation L) : (h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S' ≠ ∞ := by
  classical
  have hX : h.A.GeneratedSublattice (DenseRationalPlaceSystem.is_big_o_finset_sum (h.e κ S) (h.e κ S')) := DenseRationalPlaceSystem.generated_sublattice_combine (h.generated_sublattice_restrict_scalars S hS) (h.generated_sublattice_restrict_scalars S' hS')
  have hfin : h.A.matrix_subspace_measure (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (DenseRationalPlaceSystem.is_big_o_finset_sum (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.local_matrix_error p.1.P (derivation_frame_base_change h.ω (toPol_101 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.sum_index_submodule S')) =
        h.A.local_matrix_error p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (DenseRationalPlaceSystem.is_big_o_finset_sum (h.e κ S) (h.e κ S')) := by
    rw [extension_sum_index_submodule, base_change_from_cols_one]
    exact DenseRationalPlaceSystem.local_matrix_error_reindex p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.lift_eq_sum_outer_products p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (toPol_101 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.sum_index_submodule S')
  rw [Finset.sum_singleton, hA] at hle
  rw [prime_local_discrepancy_comparison]
  exact ne_top_of_le_ne_top (DenseRationalPlaceSystem.prime_bound_sum_ne_top p.1.P hfin) hle

end GaloisDescent_2
end com_125.Field
