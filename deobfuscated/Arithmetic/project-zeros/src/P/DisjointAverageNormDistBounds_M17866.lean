module

public import Mathlib

@[expose] public section

open Filter Finsupp

open scoped BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2

section Reduction

variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def disjoint_average_norm_dist_bounds (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero

def extend_finsupp_end (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => disjoint_average_norm_dist_bounds φ (f (single l 1))

theorem finsupp_transform_add (a b : ℕ →₀ R) : disjoint_average_norm_dist_bounds φ (a + b) = disjoint_average_norm_dist_bounds φ a + disjoint_average_norm_dist_bounds φ b := by ext; simp [disjoint_average_norm_dist_bounds]

theorem finite_support_map_smul (c : R) (a : ℕ →₀ R) : disjoint_average_norm_dist_bounds φ (c • a) = φ c • disjoint_average_norm_dist_bounds φ a := by
  ext; simp [disjoint_average_norm_dist_bounds]

theorem map_finsupp_single (l : ℕ) (c : R) : disjoint_average_norm_dist_bounds φ (single l c) = single l (φ c) := by
  simp [disjoint_average_norm_dist_bounds]

theorem extend_finsupp_end_single (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    extend_finsupp_end φ f (single l 1) = disjoint_average_norm_dist_bounds φ (f (single l 1)) := by
  simp [extend_finsupp_end]

theorem endomorphism_average_comm (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    extend_finsupp_end φ f (disjoint_average_norm_dist_bounds φ a) = disjoint_average_norm_dist_bounds φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [disjoint_average_norm_dist_bounds]
  | add x y hx hy => rw [finsupp_transform_add, map_add, hx, hy, map_add, finsupp_transform_add]
  | single l c =>
    rw [map_finsupp_single, ← smul_single_one, map_smul, extend_finsupp_end_single, ← smul_single_one _ c, map_smul,
      finite_support_map_smul]

theorem extend_finsupp_end_one : extend_finsupp_end φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [extend_finsupp_end_single, map_finsupp_single]

theorem extend_finsupp_end_mul (f f' : Module.End R (ℕ →₀ R)) : extend_finsupp_end φ (f * f') = extend_finsupp_end φ f * extend_finsupp_end φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [extend_finsupp_end_single, endomorphism_average_comm]

theorem extend_finsupp_end_comp_eq_id {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    extend_finsupp_end φ f ∘ₗ extend_finsupp_end φ f' = LinearMap.id :=
  (extend_finsupp_end_mul φ f f').symm.trans (by rw [show f * f' = 1 from h, extend_finsupp_end_one]; rfl)

def extend_finsupp_equiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (extend_finsupp_end φ g.toLinearMap) (extend_finsupp_end φ g.symm.toLinearMap)
    (extend_finsupp_end_comp_eq_id φ g.comp_symm) (extend_finsupp_end_comp_eq_id φ g.symm_comp)

theorem extend_finsupp_equiv_apply (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) :
    extend_finsupp_equiv φ g a = extend_finsupp_end φ g.toLinearMap a := by
  rfl

structure WronskianValuationBounds where
  sec : K → R
  independence_identity : sec 0 = 0
  const_mul_map_mem_section : sec 1 = 1
  map_section : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : WronskianValuationBounds φ)

def WronskianValuationBounds.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.independence_identity

theorem WronskianValuationBounds.map_lift_eq_self (a : ℕ →₀ K) : disjoint_average_norm_dist_bounds φ (T.lift a) = a := by
  ext; simp [disjoint_average_norm_dist_bounds, WronskianValuationBounds.lift, T.map_section]

theorem WronskianValuationBounds.lift_single_one (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [WronskianValuationBounds.lift, T.const_mul_map_mem_section]

theorem WronskianValuationBounds.support_lift_subset (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem WronskianValuationBounds.exists_nonzero_smul_of_common_image {a : ℕ →₀ R} (h : disjoint_average_norm_dist_bounds φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [disjoint_average_norm_dist_bounds] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem WronskianValuationBounds.is_unit_of_extension_eq_one {f : Module.End R (ℕ →₀ R)} (h : extend_finsupp_end φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.exists_nonzero_smul_of_common_image (a := (f - 1) a) <| by
    have e := endomorphism_average_comm φ f a; rw [h] at e; ext n; simpa [disjoint_average_norm_dist_bounds, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  simpa using (show IsNilpotent (f - 1) by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)).isUnit_one_add

include T in
theorem WronskianValuationBounds.exists_continuous_linear_equiv_uniformization (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (wed_100 : ∀ l, disjoint_average_norm_dist_bounds φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), extend_finsupp_equiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : extend_finsupp_end φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [extend_finsupp_end_single, F, wed_100]
  have hG : extend_finsupp_end φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [extend_finsupp_end_single, G, T.map_lift_eq_self]
  have u1 := T.is_unit_of_extension_eq_one (f := G * F) (by rw [extend_finsupp_end_mul, hG, hF]; ext; simp)
  have mem_subfield_of_algebraic_sequence := T.is_unit_of_extension_eq_one (f := F * G) (by rw [extend_finsupp_end_mul, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 mem_subfield_of_algebraic_sequence
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) mem_subfield_of_algebraic_sequence.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem sum_extend_inl {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

theorem exists_eventually_fixed_linear_equiv {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let extend_rational_matrix_algebra := Module.Basis.sumExtend hA
  let add_le_of_power_bounds := Module.Basis.sumExtend hB
  have := Module.Finite.finite_basis extend_rational_matrix_algebra; have := Module.Finite.finite_basis add_le_of_power_bounds
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hA)
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hB)
  have hc := Nat.card_congr (add_le_of_power_bounds.indexEquiv extend_rational_matrix_algebra)
  rw [Nat.card_sum, Nat.card_sum, Nat.add_left_cancel_iff] at hc
  obtain ⟨τ⟩ := Finite.card_eq.1 hc
  let P := W.prodEquivOfIsCompl U hWU
  let f := add_le_of_power_bounds.equiv extend_rational_matrix_algebra ((Equiv.refl σ).sumCongr τ)
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    have hf : f (B l) = A l := by
      rw [← sum_extend_inl hB, Module.Basis.equiv_apply]; exact sum_extend_inl _ l
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P, hf, A]

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2
