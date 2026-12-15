module
public import P.ModularAgreementCount_M93163
public import P.SumMinShiftDivPow_M14223
public import P.WeightedNormMulLe_M28635

@[expose] public section

namespace Ari_102.PolynomialEliminationData.prime_transform_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma coordinate_family_height_bound (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (hd : ∀ i, depends_on_one_coordinate (ad · i)) :
    ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData, has_prescribed_valuation_exponents (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, integral_field_realization_norm_of_coords (y (x g) c) ≤ m) →
        Θ x = weighted_norm_mul_le H D vr fun g c => integral_field_realization_norm_of_coords (y (x g) c) := by
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, depends_on_one_coordinate fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).exists_polynomial_lift_with_support _
  have ho : ∀ j k, depends_on_one_coordinate fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  have hd' : ∀ i, depends_on_one_coordinate fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).exists_polynomial_lift_with_support _
  have hB : card (modular_matrix_space T) = 2 ^ T := by simp [modular_matrix_space]
  have hoff : ∀ j, dot_product_pos_of_intertwining vr (fun (_ : modular_matrix_space T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using dot_product_le_card_mul vr (n := fun (_ : modular_matrix_space T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨h_arg_3045, h3, spe_100⟩ := exists_indexed_valuation_function (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := dot_product_pos_of_intertwining vr (fun (_ : modular_matrix_space T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := prescribed_exponents_of_coordinate_dependence (T := T) vr hy' ho
  have h2 := joint_filtration_forall (T := T) (joint_weight_filtration_forall fun j => weight_filtration_interval_indicator (fun k => ho j k) (H 0)
    (dot_product_pos_of_intertwining vr (fun (_ : modular_matrix_space T) _ => D) j) (H j))
  refine ⟨_, prescribed_exponents_mono_congr (prescribed_exponents_sum (real_matrix_map_mul (real_matrix_map_mul h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : modular_matrix_space T → C → ℕ := fun g c => integral_field_realization_norm_of_coords (y (x g) c) with hn
    have hN : ∀ j, dot_product_pos_of_intertwining vr n j < 2 ^ w := fun j => by
      have := dot_product_le_card_mul vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let exi_122 : modular_matrix_space T → Fin (r + 1) × Fin w → F := fun _ q => valuation_nat_cast_eq_one_of_ne_zero w (dot_product_pos_of_intertwining vr n q.1) q.2
    have analytic_polynomial_condition_of_special_linear : ∀ g j, integral_field_realization_norm_of_coords (fun k => exi_122 g (j, k)) = dot_product_pos_of_intertwining vr n j := fun g j => decode_encode_of_lt_two_pow (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single exi_122 (fun b _ hb => ?_) (by simp)]
    · rw [indicator_eq_one_of_true (fun j g => by rw [analytic_polynomial_condition_of_special_linear g]; rfl), one_mul]
      by_cases hW : NumberFieldApproximationData H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [indicator_eq_one_of_true (fun g j => by rw [analytic_polynomial_condition_of_special_linear g]; exact hW j), one_mul,
          spe_100 _ (dot_product_pos_of_intertwining vr n (Fin.last r)) (fun g => hx g) (fun g => analytic_polynomial_condition_of_special_linear g _) (by omega) (by rw [h0] at hl; omega)]
        simp [weighted_norm_mul_le, hW]
      · rw [indicator_eq_zero_of_not (fun h => hW fun j => by simpa [analytic_polynomial_condition_of_special_linear] using h 0 j), zero_mul]
        simp [weighted_norm_mul_le, hW]
    · rw [indicator_eq_zero_of_not, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (binary_encoding_injective ((hP q.1 g).trans (analytic_polynomial_condition_of_special_linear g q.1).symm)) q.2

structure SignedNeighborSystem (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  sign_level_one : ∀ c, differential_data_joint_weight_filtration 1 fun x => (sg c x : DifferentialHeightData)
  graph_level_one : ∀ c k, differential_data_joint_weight_filtration 1 fun x : R ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  card_le_of_surj_on : ∀ c x, integral_field_realization_norm_of_coords (nb c x) ≤ m

lemma exists_modular_coordinate_transform (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : SignedNeighborSystem C R (r + 1) v m) (arg : C → R → modular_matrix_space T × ι) (ad : Fin T → ι) :
    ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData, has_prescribed_valuation_exponents (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          weighted_norm_mul_le H D K.var fun g c => integral_field_realization_norm_of_coords (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : DifferentialHeightData) := by
  classical
  have hy : ∀ c i, depends_on_one_coordinate fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  have hd : ∀ i, depends_on_one_coordinate fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  obtain ⟨h_arg_2937, h_arg_5601, em⟩ := coordinate_family_height_bound (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : joint_weight_filtration (card C * (card (Fin v) * 1)) fun q : modular_matrix_space T × (ι ⊕ C × Fin v) → F =>
      algebraic_independent_of_adjoin_eq_top (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    joint_weight_filtration_forall fun c => joint_weight_filtration_forall fun k => joint_weight_filtration_congr (joint_weight_filtration_reindex (joint_weight_filtration.lift (K.graph_level_one c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : joint_weight_filtration (card C * 1) fun q : modular_matrix_space T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : DifferentialHeightData) :=
    joint_weight_filtration_prod fun c => joint_weight_filtration_reindex (joint_weight_filtration.lift (K.sign_level_one c)) (arg c)
  refine ⟨_, prescribed_exponents_mono_congr (real_matrix_map_mul (prescribed_exponents_of_prefix_permutation hs) (prescribed_exponents_sum (real_matrix_map_mul (translated_predicate_independence hc) h_arg_5601))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let exi_122 : modular_matrix_space T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single exi_122 (fun b _ hb => ?_) (by simp)]
    · rw [indicator_eq_one_of_true (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.card_le_of_surj_on c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [indicator_eq_zero_of_not, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

omit [Val] [Fintype C] in
def SignedNeighborSystem.exi_108 {C' : Type} (K : SignedNeighborSystem C R r v m) (f : C' → C) : SignedNeighborSystem C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.sign_level_one _, fun _ => K.graph_level_one _,
    fun _ => K.card_le_of_surj_on _⟩

omit [Val] in
theorem signed_neighbor_height_estimate {V : Val} {s α : ℕ} {I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : SignedNeighborSystem (@padic_presentation_condition V) (@ConjugateIntegralOrder V) (r + 1) v m) (hK : ∀ f x, @padic_presentation_condition.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((integral_field_realization_norm_of_coords (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @differential_height_family_condition V _ _ _ s α Φ) : ∃ Ψ : I → (modular_matrix_space T → ι → F) → ℤ,
      @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : DifferentialHeightData)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * local_derivation_defect_le H (r + 1) (tripotent_period_estimate (Finsupp.single 0 (H 0)) * Φ i x) := by
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, PeriodGrowthBounds, _, _, arg, rel, hA, h_le_1542, hΘ⟩, hd⟩ := h
  have h_lt_825 : 2 ^ T * (card PeriodGrowthBounds * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_le_1542)) hm
  obtain ⟨h_arg_7248, h_le_8218, exists_unique_adic_variable_lift⟩ := @exists_modular_coordinate_transform Val.aeval_zero_of_universal_vanishing (((E ⊕ Fin T) ⊕ ι) ⊕ A) PeriodGrowthBounds (@ConjugateIntegralOrder V) _ T r v w m D h₀ H hH h0 hw h_lt_825 hD
    (K.exi_108 rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : modular_matrix_space T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      weighted_norm_mul_le H D (fun c => K.var (rel c)) fun g c => integral_field_realization_norm_of_coords (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : modular_matrix_space T → A → F, h_arg_7248 fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @prescribed_exponents_mono_congr Val.aeval_zero_of_universal_vanishing _ _ _ _ _ _ (@prescribed_exponents_sum Val.aeval_zero_of_universal_vanishing _ _ _ A _ _ h_le_8218) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) h_le_1542
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [exists_unique_adic_variable_lift _ fun g j => rfl]
    simp only [key, SignedNeighborSystem.exi_108]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, local_derivation_defect_le, differential_weight_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← local_derivation_defect_le, monoid_algebra_product_expansion hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
