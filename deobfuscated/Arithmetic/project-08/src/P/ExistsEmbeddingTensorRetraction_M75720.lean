module

public import P.DerivationsOfTranscendenceBasis_M12838
public import P.CurveIntegralityCorollary_M06321
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace IntermediateFieldAdjoin_2

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)

theorem aeval_eq_map_adjoin_gen (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_basis_dual_eq_table (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [dedekind_extension_property.trace_mul_aeval, mul_comm (𝓑.dual a), 𝓑.trace_dual_basis_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem basis_mul_dual_eq_sum (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← tower_pairing_reduction.sum_trace_smul_dual 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, trace_basis_dual_eq_table]

theorem trace_basis_eq_sum_table (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [aeval_eq_map_adjoin_gen 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem sum_basis_mul_dual : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← tower_pairing_reduction.sum_trace_smul_dual 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← tower_pairing_reduction.sum_trace_smul_dual 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, trace_basis_eq_sum_table, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => trace_basis_dual_eq_table 𝓑 l l j

end Dual

section IndependentSum

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def exists_simultaneous_valuation_witness (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def auxiliary_difference_polynomial (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem derivation_aeval_eq_sum (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem weierstrass_operator_add (a b : Fin (𝓑.m + 1) → L[X]) : exists_simultaneous_valuation_witness 𝓑 φ (a + b) = exists_simultaneous_valuation_witness 𝓑 φ a + exists_simultaneous_valuation_witness 𝓑 φ b := by
  simp [exists_simultaneous_valuation_witness, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem basis_expansion_const_mul (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    exists_simultaneous_valuation_witness 𝓑 φ (fun l => C c * a l) = algebraMap L A c * exists_simultaneous_valuation_witness 𝓑 φ a := by
  simp [exists_simultaneous_valuation_witness, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem eval_single_eq_coordinate (q : L[X]) :
    exists_simultaneous_valuation_witness 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [exists_simultaneous_valuation_witness, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.pow_zero_eq]

omit [Algebra k L] [IsScalarTower k L A] in
theorem valuation_witness_const (c : L) :
    exists_simultaneous_valuation_witness 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [eval_single_eq_coordinate, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem valuation_witness_reindex (a b : Fin (𝓑.m + 1) → L[X]) : exists_simultaneous_valuation_witness 𝓑 φ (a - b) = exists_simultaneous_valuation_witness 𝓑 φ a - exists_simultaneous_valuation_witness 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← weierstrass_operator_add, sub_add_cancel]

theorem siegel_interpolation_relation (a b : Fin (𝓑.m + 1) → L[X]) :
    exists_simultaneous_valuation_witness 𝓑 φ a * exists_simultaneous_valuation_witness 𝓑 φ b = exists_simultaneous_valuation_witness 𝓑 φ (auxiliary_difference_polynomial 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : exists_simultaneous_valuation_witness 𝓑 φ (auxiliary_difference_polynomial 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [exists_simultaneous_valuation_witness, auxiliary_difference_polynomial, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, exists_simultaneous_valuation_witness, exists_simultaneous_valuation_witness, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end IndependentSum

section affine_ratio_cover_point_coordinates

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

omit [DecidableEq ι] in
theorem linear_independent_pow_mul_basis_1 (𝓑 : Med_100 k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (tower_pairing_reduction.independent_powers_transcendental 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem coefficients_eq_zero_of_expansion_zero {a : Fin (𝓑.m + 1) → P.L[X]} (h : exists_simultaneous_valuation_witness 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((linear_independent_pow_mul_basis_1 𝓑 N).comp e e.injective)
  have h_linIndep_29 : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : exists_simultaneous_valuation_witness 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, exists_simultaneous_valuation_witness]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 h_linIndep_29 (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem injective_of_linear_independent {a b : Fin (𝓑.m + 1) → P.L[X]} (h : exists_simultaneous_valuation_witness 𝓑 Y.y a = exists_simultaneous_valuation_witness 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (coefficients_eq_zero_of_expansion_zero Y (by rw [valuation_witness_reindex, h, sub_self]))

theorem rational_eval_of_projective_valuation {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (coefficients_eq_zero_of_expansion_zero Y (by rw [eval_single_eq_coordinate]; exact h)) 0
  simp at this
  exact hq this

def generated_field_subalgebra : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, exists_simultaneous_valuation_witness 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨auxiliary_difference_polynomial 𝓑 a b, (siegel_interpolation_relation 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, weierstrass_operator_add 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, valuation_witness_const 𝓑 Y.y c⟩

theorem mem_generated_field_subalgebra_iff {f : Y.E} : f ∈ generated_field_subalgebra Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], exists_simultaneous_valuation_witness 𝓑 Y.y a = f := Iff.rfl

def exists_embedding_tensor_retraction (f : generated_field_subalgebra Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem valuation_witness_retraction (f : generated_field_subalgebra Y) : exists_simultaneous_valuation_witness 𝓑 Y.y (exists_embedding_tensor_retraction Y f) = f := Classical.choose_spec f.2

theorem retraction_of_witness {f : generated_field_subalgebra Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : exists_simultaneous_valuation_witness 𝓑 Y.y a = f) : exists_embedding_tensor_retraction Y f = a :=
  injective_of_linear_independent Y ((valuation_witness_retraction Y f).trans h.symm)

theorem aeval_mem_of_integral_coeffs (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ generated_field_subalgebra Y := ⟨_, eval_single_eq_coordinate 𝓑 Y.y q⟩

theorem period_image_mem_generated_subalgebra (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ generated_field_subalgebra Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [exists_simultaneous_valuation_witness, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end affine_ratio_cover_point_coordinates

end IntermediateFieldAdjoin_2
end Corollaries_1.Curves_1
