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
theorem finite_support_map_smul (c : R) (a : ℕ →₀ R) : disjoint_average_norm_dist_bounds φ (c • a) = φ c • disjoint_average_norm_dist_bounds φ a := by ext; simp [disjoint_average_norm_dist_bounds]
theorem map_finsupp_single (l : ℕ) (c : R) : disjoint_average_norm_dist_bounds φ (single l c) = single l (φ c) := mapRange_single
theorem extend_finsupp_end_single (f : Module.End R (ℕ →₀ R)) (l : ℕ) : extend_finsupp_end φ f (single l 1) = disjoint_average_norm_dist_bounds φ (f (single l 1)) := by
  simp [extend_finsupp_end]
theorem endomorphism_average_comm (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : extend_finsupp_end φ f (disjoint_average_norm_dist_bounds φ a) = disjoint_average_norm_dist_bounds φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [disjoint_average_norm_dist_bounds]
  | add a b ha hb => rw [finsupp_transform_add, map_add, ha, hb, map_add, finsupp_transform_add]
  | single l c =>
    rw [map_finsupp_single, ← smul_single_one, map_smul, extend_finsupp_end_single, ← smul_single_one l c, map_smul, finite_support_map_smul]
theorem extend_finsupp_end_one : extend_finsupp_end φ 1 = 1 := by
  ext l : 2
  simp [extend_finsupp_end_single, map_finsupp_single]
theorem extend_finsupp_end_mul (f f' : Module.End R (ℕ →₀ R)) : extend_finsupp_end φ (f * f') = extend_finsupp_end φ f * extend_finsupp_end φ f' := by
  ext l : 2
  simp [extend_finsupp_end_single, endomorphism_average_comm]
theorem extend_finsupp_end_comp_eq_id {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    extend_finsupp_end φ f ∘ₗ extend_finsupp_end φ f' = LinearMap.id :=
  (extend_finsupp_end_mul φ f f').symm.trans ((congrArg (extend_finsupp_end φ) h).trans (extend_finsupp_end_one φ))
def extend_finsupp_equiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (extend_finsupp_end φ g.toLinearMap) (extend_finsupp_end φ g.symm.toLinearMap)
    (extend_finsupp_end_comp_eq_id φ g.comp_symm) (extend_finsupp_end_comp_eq_id φ g.symm_comp)
theorem extend_finsupp_equiv_apply (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : extend_finsupp_equiv φ g a = extend_finsupp_end φ g.toLinearMap a := rfl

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
theorem WronskianValuationBounds.map_lift_eq_self (a : ℕ →₀ K) : disjoint_average_norm_dist_bounds φ (T.lift a) = a := by ext; simp [disjoint_average_norm_dist_bounds, WronskianValuationBounds.lift, T.map_section]
theorem WronskianValuationBounds.lift_single_one (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [WronskianValuationBounds.lift, T.const_mul_map_mem_section]
theorem WronskianValuationBounds.support_lift_subset (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem WronskianValuationBounds.exists_nonzero_smul_of_common_image {a : ℕ →₀ R} (h : disjoint_average_norm_dist_bounds φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [disjoint_average_norm_dist_bounds] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem WronskianValuationBounds.is_unit_of_extension_eq_one {f : Module.End R (ℕ →₀ R)} (h : extend_finsupp_end φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.exists_nonzero_smul_of_common_image <| by
    have := endomorphism_average_comm φ f a
    rw [h] at this
    ext l
    simpa [disjoint_average_norm_dist_bounds, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem WronskianValuationBounds.exists_continuous_linear_equiv_uniformization (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (wed_100 : ∀ l, disjoint_average_norm_dist_bounds φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), extend_finsupp_equiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : extend_finsupp_end φ f = h.toLinearMap := by
    ext l : 2
    simp [extend_finsupp_end_single, f, wed_100]
  have hf' : extend_finsupp_end φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [extend_finsupp_end_single, f', T.map_lift_eq_self]
  have right : IsUnit (f * f') := T.is_unit_of_extension_eq_one (by rw [extend_finsupp_end_mul, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.is_unit_of_extension_eq_one (by rw [extend_finsupp_end_mul, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem exists_eventually_fixed_linear_equiv {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have wed_100 : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span wed_100).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span wed_100 l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2
