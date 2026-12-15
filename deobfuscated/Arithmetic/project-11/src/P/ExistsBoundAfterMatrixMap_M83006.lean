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
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : modular_matrix_space T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, dot_product_pos_of_intertwining vr n j < 2 ^ w := fun n hn j =>
    (dot_product_le_card_mul vr hn j).trans_lt (by simpa using hm)
  let off := dot_product_pos_of_intertwining vr fun (_ : modular_matrix_space T) _ => D
  have sums_1 := prescribed_exponents_of_coordinate_dependence (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).exists_polynomial_lift_with_support Sum.inl) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have product_differential_height := joint_filtration_forall (T := T) (joint_weight_filtration_forall fun j : Fin (r + 1) =>
    weight_filtration_interval_indicator (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := exists_indexed_valuation_function (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (fun i => (hd i).exists_polynomial_lift_with_support Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, exists_nonzero_twisted_power_sum.mono (prescribed_exponents_sum (real_matrix_map_mul sums_1 (real_matrix_map_mul product_differential_height hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => integral_field_realization_norm_of_coords (y (x g) c)
  let b₀ : modular_matrix_space T → B → F := fun _ p => valuation_nat_cast_eq_one_of_ne_zero w (dot_product_pos_of_intertwining vr n p.1) p.2
  have hb : ∀ g j, integral_field_realization_norm_of_coords (fun i => b₀ g (j, i)) = dot_product_pos_of_intertwining vr n j := fun g j => decode_encode_of_lt_two_pow (small n hy j)
  have h_loc_15582 : ∀ b : modular_matrix_space T → B → F, (∀ j g, integral_field_realization_norm_of_coords (fun i => b g (j, i)) = dot_product_pos_of_intertwining vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (tuple_eq_of_code (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (indicator_congr (h_loc_15582 b))).trans ((sum_indicator_eq_mul _ _).trans ?_)
  simp only [hb, forall_const]
  change algebraic_independent_of_adjoin_eq_top (NumberFieldApproximationData H D vr n) * _ = ((weighted_norm_mul_le H D vr n : ℤ) : DifferentialHeightData)
  rw [weighted_norm_mul_le]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [indicator_eq_one_of_true hw, one_mul, e _ (dot_product_pos_of_intertwining vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [indicator_eq_zero_of_not hw]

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
  have exists_compatible_eighth_power_lifts := prescribed_exponents_of_prefix_permutation (joint_weight_filtration_prod fun c => joint_weight_filtration_reindex (K.sign_level_one c).lift (arg c))
  have weighted_product_bound_2 := translated_predicate_independence (joint_weight_filtration_forall fun p : C × Fin v => joint_weight_filtration_reindex (κ := modular_matrix_space T × (ι ⊕ C × Fin v))
    (K.graph_level_one p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := coordinate_family_height_bound (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine ⟨_, exists_nonzero_twisted_power_sum.mono (real_matrix_map_mul exists_compatible_eighth_power_lifts (prescribed_exponents_sum (real_matrix_map_mul weighted_product_bound_2 hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : modular_matrix_space T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have h_loc_15582 : ∀ b : modular_matrix_space T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (indicator_congr (h_loc_15582 b))).trans ((sum_indicator_eq_mul _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.card_le_of_surj_on c fun t => x (g + (arg c t).1) (arg c t).2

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
  let _ := Val.aeval_zero_of_universal_vanishing
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨scale_eq_1, h_ne_zero_973, e⟩ := exists_modular_coordinate_transform hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.exi_108 rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (modular_matrix_space T → ι → F) → (modular_matrix_space T → A → F) → modular_matrix_space T → C → @ConjugateIntegralOrder V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    weighted_norm_mul_le H D (fun c => K.var (rel c)) fun g c => integral_field_realization_norm_of_coords (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      exists_nonzero_twisted_power_sum.mono (prescribed_exponents_sum h_ne_zero_973) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have sta_101 : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [sta_101, SignedNeighborSystem.exi_108]
  · rw [← hΦ, hΘ, mul_sum, local_derivation_defect_le, differential_weight_sum, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (monoid_algebra_product_expansion hH _ _ _).symm

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
