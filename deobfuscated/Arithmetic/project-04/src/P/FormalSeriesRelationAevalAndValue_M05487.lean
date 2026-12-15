module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace valuation_bound
variable {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F] [Algebra k F]

def stalk_equiv_local_ring (x : V.X) : V.X.presheaf.stalk x ≃+* localRing_1 x :=
  RingEquiv.ofBijective (algebraMap (V.X.presheaf.stalk x) V.K).rangeRestrict
    ⟨fun _ _ h => stalk_to_function_field_injective x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def toFieldValuedPoint (P : V.FieldValuedPoint F) : w_arith.V.FieldValuedPoint V.K F where
  A := localRing_1 P.pt
  φ := P.eval.comp (stalk_equiv_local_ring P.pt).symm.toRingHom

theorem mem_local_ring_iff_series (P : V.FieldValuedPoint F) (f : V.K) : f ∈ (toFieldValuedPoint P).A ↔ formal_series_relation P.pt f := Iff.rfl

private theorem point_map_apply (P : V.FieldValuedPoint F) (y : localRing_1 P.pt) : (toFieldValuedPoint P).φ y = P.value_1 y := by
  obtain ⟨_, a, rfl⟩ := y
  rw [ProperIntegralVariety.FieldValuedPoint.homogeneous_coeff_scalar_tower]
  exact congrArg P.eval ((RingEquiv.symm_apply_eq _).2 rfl)

theorem converted_point_value (P : V.FieldValuedPoint F) : (toFieldValuedPoint P).val = P.value_1 := by
  funext y
  unfold w_arith.V.FieldValuedPoint.val
  split_ifs with h
  · exact point_map_apply P ⟨y, h⟩
  · show 0 = Function.extend (algebraMap _ V.K) P.eval 0 y
    rw [Function.extend_apply' _ _ _ h]
    rfl

private theorem formal_series_relation_aeval_and_value (P : V.FieldValuedPoint F) {σ : Type} {w : σ → V.K} (hw : ∀ j, formal_series_relation P.pt (w j))
    (p : MvPolynomial σ ℤ) : formal_series_relation P.pt (MvPolynomial.aeval w p) ∧
      P.value_1 (MvPolynomial.aeval w p) = MvPolynomial.aeval (P.value_1 ∘ w) p := by
  let w₀ : σ → localRing_1 P.pt := fun j => ⟨w j, hw j⟩
  have key : ∀ {S : Type} [CommRing S] (ψ : localRing_1 P.pt →+* S),
      ψ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (ψ ∘ w₀) p := by
    intro S _ ψ
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
      RingHom.ext_int (ψ.comp _) (algebraMap ℤ S)]
  have h₁ : MvPolynomial.aeval w p = ((MvPolynomial.aeval w₀ p : localRing_1 P.pt) : V.K) :=
    (key (localRing_1 P.pt).subtype).symm
  have h₂ : (toFieldValuedPoint P).φ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (P.value_1 ∘ w) p :=
    (key (toFieldValuedPoint P).φ).trans (congrArg (fun u => MvPolynomial.aeval u p) (funext fun j => point_map_apply P (w₀ j)))
  rw [h₁]
  exact ⟨(MvPolynomial.aeval w₀ p).2, (point_map_apply P _).symm.trans h₂⟩

theorem regular_value_size_bound [NumberField k] {G G' : ℕ → ℕ} (hG : Lift G G') (hL : Pol_100.EquivariantRadialContraction G) {q s g : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) (h𝒜 : 𝒜.Pol_100 g) [NumberField F] (P : V.FieldValuedPoint F) (hP : P.pt ∈ (𝒜.U 0).1) {f : V.K}
    (hf : Alg_102 g 𝒜.τ f) (hreg : ¬ formal_series_relation P.pt f) : Exceptional_1 (G' g) (P.value_1 ∘ 𝒜.τ) := by
  obtain ⟨-, -, -, -, har_101, -, -, -, h_loc_23042, -⟩ := hL
  have hlt : ∀ b, b < G b := fun b => calc
    b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.1.2 b
  have hmono : ∀ {σ : Type} {e e' : ℕ} (H : MvPolynomial σ ℤ), e ≤ e' → Bounded_1 e H → Bounded_1 e' H :=
    fun _ he hH => ⟨hH.1.trans he, hH.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  let E : FinitelyIndexedField := ⟨V.K, Fin V.dim, 𝒜.τ, 𝒜.independent⟩
  have hsg := h𝒜.1
  have hbase : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hdim : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hbase
  have map_product_le_add_degree_1 : E.Inv_100 g (𝒜.t 0) := ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
    h𝒜.2 0⟩
  have hgen : f ∈ gen (𝒜.t 0) := by rw [𝒜.local_ratio_and_ne_zero]; trivial
  obtain ⟨a, b, -, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := har_101 E g (Fin s) (𝒜.t 0) f map_product_le_add_degree_1 hf hgen
  have ht : ∀ j, formal_series_relation P.pt (𝒜.t 0 j) := fun j =>
    (𝒜.exists_derivation_test_family 0 (𝒜.t 0 j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hspec : Specialises_1 (𝒜.t 0) (P.value_1 ∘ 𝒜.t 0) := fun p hp => by
    rw [← (formal_series_relation_aeval_and_value P ht p).2, hp, ← map_zero (algebraMap k V.K), ProperIntegralVariety.FieldValuedPoint.stalk_closed_point_to_apply, map_zero]
  have com_102 : MvPolynomial.aeval (P.value_1 ∘ 𝒜.t 0) b = 0 := by
    rw [← (formal_series_relation_aeval_and_value P ht b).2]
    by_contra eva_108
    have hunit := (ProperIntegralVariety.FieldValuedPoint.value_ne_zero_iff_is_unit_at_1 P).1 eva_108
    rw [(eq_inv_mul_iff_mul_eq₀ analytic_polynomial_condition_of_special_linear).2 hab] at hreg
    exact hreg ((localRing_1 P.pt).mul_mem hunit.2.2 (formal_series_relation_aeval_and_value P ht a).1)
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h_loc_23042 E (G g) (Fin s) (𝒜.t 0) 𝒜.base b rfl
    (fun l => let ⟨R, hlo_118, hRb, hR⟩ := h𝒜.2 0 l; ⟨R, hlo_118, hmono R (hlt g).le hRb, hR⟩) hb analytic_polynomial_condition_of_special_linear
  have h_loc_11490 : Monotone fun n => G^[n] g :=
    monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact (hlt _).le
  have h_le_5658 : G (G g) ≤ G' g := (h_loc_11490 (by norm_num : 2 ≤ 99)).trans (hG.2 g)
  have hz : MvPolynomial.aeval ((P.value_1 ∘ 𝒜.t 0) ∘ 𝒜.base) H = 0 := hH F _ hspec com_102
  exact ⟨H, h_ne_zero_173, hmono H h_le_5658 h_loc_24104, hz⟩

end valuation_bound

open valuation_bound in
theorem local_valuation_bound_2 : valuation_bound := by
  intro G G' hG hL k _ _ V q s 𝒜 F _ _ _ P hP
  refine ⟨toFieldValuedPoint P, converted_point_value P, fun g h𝒜 => ?_⟩
  by_cases hgen : point_complexity_bound g 𝒜.τ (toFieldValuedPoint P)
  · exact Or.inr hgen
  · simp only [point_complexity_bound, not_forall] at hgen
    obtain ⟨f, hf, hfA⟩ := hgen
    exact Or.inl (regular_value_size_bound hG hL 𝒜 h𝒜 P hP hf hfA)

end w_arith.MonotoneChainCompleteness
