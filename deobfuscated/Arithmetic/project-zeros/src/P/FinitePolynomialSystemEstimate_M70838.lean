module

public import P.LieEquationLinearCombination_M28268
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.ExistsUniformTraceBound_M27058

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (finitary_linear_group siegel_uniformization_1 characteristic_locus fib_100 lie_preservation_equations weighted_polynomial_submodule_of_lattice_pairs)

namespace lie_equation_linear_combination

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def vector_covector_operator (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem vector_covector_operator_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    vector_covector_operator a f x = x + ∑ k, f k x • a k := by
  simp [vector_covector_operator]

theorem vector_covector_operator_add {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : vector_covector_operator a f (vector_covector_operator b f x) = vector_covector_operator (a + b) f x := by
  simp only [vector_covector_operator_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem vector_covector_operator_zero (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : vector_covector_operator 0 f x = x := by
  simp [vector_covector_operator_apply]

def finite_polynomial_system_estimate (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (vector_covector_operator a f) (vector_covector_operator (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, vector_covector_operator_add (fun j k => by simp [h]), add_neg_cancel, vector_covector_operator_zero]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, vector_covector_operator_add h, neg_add_cancel, vector_covector_operator_zero]; rfl)

def finitary_transvection (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : finitary_linear_group R :=
  ⟨finite_polynomial_system_estimate a f h, hf.mono fun n hn => by simp [finite_polynomial_system_estimate, vector_covector_operator_apply, hn]⟩

theorem finsupp_transform_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (finitary_transvection a f h hf).1 x = x + ∑ k, f k x • a k :=
  vector_covector_operator_apply a f x

theorem operator_preserves_first_coordinate (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (finitary_transvection a f h hf).1 x 0 = x 0 := by
  rw [finsupp_transform_apply]
  simp [ha]

theorem finsupp_dual_coordinate_relation [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (height_cons_one_le_sum : ∀ k, v k 0 = 0)
    (h_ne_zero_999 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_loc_9247 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : finitary_linear_group R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_loc_9247]
  let E₁ := finitary_transvection v f h1 hf1
  let E₂ := finitary_transvection (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, operator_preserves_first_coordinate _ _ _ _ (fun k => by simp [hc0 k]),
      operator_preserves_first_coordinate _ _ _ _ height_cons_one_le_sum]
  · rw [hmul, finsupp_transform_apply, finsupp_transform_apply]
    simp [f, h_ne_zero_999, hc0]
  · rw [hmul, finsupp_transform_apply, finsupp_transform_apply]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_loc_9247, hd]

theorem surjective_of_siegel_uniformization {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra eva_108
  push Not at eva_108
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => eva_108 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [Ari_102.PrimeLocalAnalysis.thi_100, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem split_index_bounds (A : Type) [Fintype A] (k : A) : 0 < split_two_indices A k ∧ split_two_indices A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem mem_unit_hyperplane_iff {p m : ℕ} (x : weighted_polynomial_submodule_of_lattice_pairs p m) : x ∈ Ari_102.Pri_101.hyp (1 : fib_100 p m) 0 ↔ x 0 = 0 := by
  have : Ari_102.Pri_101.hyp (1 : fib_100 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hlo_200 => hl (hlo_200 ▸ h0)⟩

end lie_equation_linear_combination

theorem prime_residue_condition_holds_8 : lie_equation_linear_combination := by
  intro p _ m A A' _ _ _ _ Z L _ h_mem_505
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := lie_equation_linear_combination.surjective_of_siegel_uniformization h_mem_505 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => split_two_indices A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (split_two_indices A).injective (by simpa [c] using h)
  have hA := lie_equation_linear_combination.split_index_bounds A
  have hA' := lie_equation_linear_combination.split_index_bounds A'
  have h_loc_24499 : ∀ j k, split_two_indices A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have h_loc_4555 : ∀ β k, split_two_indices A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_loc_16074, hS⟩ := lie_equation_linear_combination.finsupp_dual_coordinate_relation (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (split_two_indices A k) 1) (fun j => Finsupp.lapply (split_two_indices A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [h_loc_24499 j k]) (fun j k => by simp [Ne.symm (h_loc_24499 j k)])
    (fun j k => by simp [Finsupp.single_apply, (split_two_indices A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (split_two_indices A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (split_two_indices A' β)
  have wed_100 : ∀ k l, (∀ β, split_two_indices A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (split_two_indices A' β) := fun j x => by simp [ψ]
  have h_loc_21870 : ∀ k β, v k (split_two_indices A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (split_two_indices A').injective.eq_iff]
  have h_ne_zero_385 : ∀ β, split_two_indices A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, adj_101, h_loc_17865, hT⟩ := lie_equation_linear_combination.finsupp_dual_coordinate_relation v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => wed_100 k 0 h_ne_zero_385)
    (fun j => by simp [hψ, h_ne_zero_385])
    (fun j k => wed_100 j _ fun β => h_loc_4555 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (h_loc_4555 β k)])
    (fun j k => by
      rw [hψ]
      simp only [h_loc_21870, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ split_two_indices A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have h_le_6181 : ∀ k, S.1.symm (Finsupp.single (split_two_indices A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_loc_23816 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, adj_101, h_loc_23816]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_loc_16074.symm, h_loc_17865]
  · ext x
    simp only [Ari_102.Pri_101.aeval_preserves_congruence, Submodule.mem_map, lie_equation_linear_combination.mem_unit_hyperplane_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [h_le_6181, hT]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
