import P.CompatibilityOfLocalConditions_M57935
import P.HomogeneousSystemOfIntegralExtension_M85983

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.PrimeIdealExtensions
open Filter MvPolynomial Set IntermediateField GT ValuedFieldExtensions_6

section
variable {k F E μ : Type} [Field k] [CharZero k] [Field F] [Field E] [Algebra F E] [Algebra k E] [Finite μ]

theorem up (sub : UniformBounds_1.parabolic_automorphism_condition) [Algebra k F] [IsScalarTower k F E] (w : μ → E) (h : GeneralType_1 k (adjoin k (range w))) :
    GeneralType_1 F (adjoin F (range w)) := by
  have le : ∀ z ∈ adjoin k (range w), z ∈ adjoin F (range w) := fun z m =>
    (adjoin_le_iff (T := (adjoin F (range w)).restrictScalars k)).2 (subset_adjoin F _) m
  let j : adjoin k (range w) →ₐ[k] adjoin F (range w) :=
    { toFun := fun z => ⟨z.1, le _ z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have top : ⊤ ≤ adjoin F (range j) := (simple_pole_generator_criterion w).ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i =>
    mem_range_self (f := j) ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩))
  exact sub k F _ _ j h ⟨(finite_range _).toFinset, by rw [Finite.coe_toFinset]; exact simple_pole_generator_criterion w⟩
    ⟨fun z => isAlgebraic_algebraMap (⟨z, top trivial⟩ : adjoin F (range j))⟩

theorem up' (sub : UniformBounds_1.parabolic_automorphism_condition) (k₀ : IntermediateField k E) (h0 : ∀ z ∈ k₀, z ∈ (algebraMap F E).fieldRange) (w : μ → E)
    (h : GeneralType_1 k₀ (adjoin k₀ (range w))) : GeneralType_1 F (adjoin F (range w)) := by
  let φ : k₀ →+* F := (algebraMap F E).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (k₀.val.toRingHom.codRestrict _ fun z => h0 _ z.2)
  letI := φ.toAlgebra
  haveI : IsScalarTower k₀ F E := .of_algebraMap_eq fun z =>
    (congrArg Subtype.val ((algebraMap F E).rangeRestrictFieldEquiv.apply_symm_apply ⟨z.1, h0 _ z.2⟩)).symm
  exact up sub w h
end

theorem field_product_uniform_bound (sub : UniformBounds_1.parabolic_automorphism_condition) (pro_100 : UniformBounds_1.local_compatibility_valuation_condition) {k F G E σ μ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : TwoPointTestFunction π) (length_sq_le : TwoPointTestFunction ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Fintype σ] [Fintype μ]
    [Algebra k F] [Algebra k E] [IsScalarTower k F E] (hk : ∀ r, algebraMap k F r = π fun _ => r) {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (pt : ∀ x : ℕ → σ → k,
      (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) →
        ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0)
    (e : μ → σ) {W : ∀ n, IntermediateField k (B n)} (hW : ∀ n, W n = adjoin k (range (ξ n ∘ e))) (g : ∀ n, GeneralType_1 k (W n)) :
    GeneralType_1 F (adjoin F (range (y ∘ e))) := by
  obtain ⟨S, hS⟩ := spec l length_sq_le ρ h hk hy pt
  obtain ⟨s, s0, hs⟩ := pro_100 k E S σ μ (algebraMap F E ∘ Subtype.val) y e
  obtain ⟨n, c, e1, e2, spe_100⟩ := hS s s0
  have g' := g n
  rw [hW n] at g'
  have le : adjoin k (range (algebraMap F E ∘ (Subtype.val : S → F))) ≤ (IsScalarTower.toAlgHom k F E).fieldRange :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => AlgHom.mem_fieldRange.2 ⟨i.1, rfl⟩)
  exact up' sub _ (fun z m => RingHom.mem_fieldRange.2 (AlgHom.mem_fieldRange.1 (le m))) _
    (hs c (B n) (ξ n) e1 (fun P m => e2 P m) (fun x m P p => spe_100 x (fun Q q => m q) P p) g')

theorem uniform_intermediate_valuation_bound : UniformBounds_1.valuation_extension_condition_136 := by
  intro sub weierstrass_prime_specialization pro_100 k _ _ _ N δ d
  by_contra H
  have H' : ∀ n, ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d ∧
      ∃ Y : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ Y ∧ GeneralPosition_1.Dominates_1 δ Y ∧ ∀ P : MvPolynomial (Fin N) k, P.totalDegree ≤ n →
        (∀ x ∈ GeneralPosition_1.poi_100 (K : Set k) Y, eval x P = 0) → ∀ x ∈ Y, eval x P = 0 := fun n => by
    by_contra! c
    exact H ⟨n, fun t ht K hK Y hY hD => (c t ht K hK Y hY hD).imp fun P p => ⟨p.1, p.2.2, p.2.1⟩⟩
  choose t ht K hK Y hY hD hP using H'
  choose L fL galois_integral_label ξ a b W hξ ha hb hW eventually_zero_of_wronskian_eq_zero inv_mem_and_exists_lift using hD
  choose T hT hY using hY
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, length_sq_le, h, hk, hy, top⟩ := exists_fields_with_algebra_structures k ξ
  obtain ⟨Ω, _, _, _, _, _, U, homogeneous_system_of_integral_extension, fU, hU⟩ := independent_field_tower_condition E l ht K hK
  have exi_122 (n) : aeval (ξ n) (b n) ≠ 0 := fun z => eventually_zero_of_wronskian_eq_zero n ((hW n).trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [z, div_zero]; exact zero_mem _)))
  have harnack_imaginary_part (n) (o : Option (Fin δ)) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, ha n _]
  obtain ⟨η, hη⟩ := lattice_product_comparison length_sq_le ρ h harnack_imaginary_part hb exi_122 hy
  have g := field_product_uniform_bound sub pro_100 l length_sq_le ρ h hk hη (exists_nearby_value_with_bounded_finset l ρ h hξ hT hY harnack_imaginary_part hb exi_122 none (fun _ => rfl) hη) (fun i => .inr (some i)) hW inv_mem_and_exists_lift
  have exi_145 : ∀ P ∉ eval_eq_zero_of_mapped_theta_vanishing F y, ∃ x : Fin N → F, (∀ i, x i ∈ U) ∧ eval_eq_zero_of_mapped_theta_vanishing F y ≤ eval_eq_zero_of_mapped_theta_vanishing F x ∧ P ∉ eval_eq_zero_of_mapped_theta_vanishing F x := fun P m => by
    obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := exists_linear_map_of_period_uniformization l length_sq_le ρ h hξ hy (Z := fun n => GeneralPosition_1.poi_100 (K n : Set k) (Y n)) (fun n _ p => p.1) hP P m
    exact ⟨fun i => π fun n => x n i, fun i => hU (fun n => x n i) (x1.mono fun n p => p.2 i), fun Q q => deformed_anticommutator Q q, cubic_parameter_bound⟩
  obtain ⟨n, hn⟩ := const l length_sq_le ρ h (ξ := fun n i => aeval (ξ n) (a n i) / aeval (ξ n) (b n)) (fun i => hη (.inr (some i)))
    (weierstrass_prime_specialization Ω F E l.ofl_100 homogeneous_system_of_integral_extension U fU _ y top exi_145 _ g)
  exact eventually_zero_of_wronskian_eq_zero n ((hW n).trans hn)

end UniformBounds_1.PrimeIdealExtensions
