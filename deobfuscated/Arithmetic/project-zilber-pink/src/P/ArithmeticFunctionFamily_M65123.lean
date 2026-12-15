module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.NumberFieldCoordinateConditions_M90321
public import P.ResiduePairLift_M41975
public import P.DifferentialCoverTransform_M59972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

theorem nonempty_integers_embedding_int (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def ring_of_integers_encoding (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (nonempty_integers_embedding_int L)

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def card_root_scale (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def integral_size_bound (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def prime_index_window_1 (Y N' : ℕ) : Finset prime_measure_index := com_125.prime_index_window Y (w.integral_size_bound Y N')

structure PrimeIndexedIdealData (ω : indexed_polynomial_family_parameter_condition) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  initial_size_pos : 0 < m₀
  initial_size_le_extension_bound : (m₀ : ℝ) ≤ w.extension_set_of_finset
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.card_root_scale Y ≤ w.extension_set_of_finset * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.extension_set_of_finset * w.card_root_scale Y
  unit : ∀ P ∈ ω.S, w.pow_100 P 1 H ≠ 0
  house_le_scaled_bound : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.card_root_scale Y
  exists_derivative_multiple_lt_degree : ∀ P ∈ ω.S, w.pow_100 P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  eq_zero_of_derivative_relation : ∀ P ∈ ω.S, w.pow_100 P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem parameter_size_condition.nonempty_prime_indexed_ideal_data {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ} (h : w.parameter_size_condition ω Y ζ) :
    Nonempty (w.PrimeIndexedIdealData ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, h_loc_6245, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, h_loc_6245,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def parameter_size_condition.valuation_estimate_of_local_coordinates {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ} (h : w.parameter_size_condition ω Y ζ) : w.PrimeIndexedIdealData ω Y ζ :=
  Classical.choice (parameter_size_condition.nonempty_prime_indexed_ideal_data w h)

namespace PrimeIndexedIdealData
variable {w} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ} (T : w.PrimeIndexedIdealData ω Y ζ)

theorem smooth_chart_lift (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.integral_size_bound Y N') ≃ mem_of_coordinate_extension w.D (Y * N'), ∀ a a' x x',
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (ψ (a, x)) - exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.is_transcendence_basis_sum_elim β
  let f : mem_of_coordinate_extension w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (exists_uniform_adjoint_residual_bound b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have orbit_height : ∀ s t : 𝓞 L, basis_coordinates_mod b (Y * N') s = basis_coordinates_mod b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← coordinates_mod_eq_zero_iff b, ← coordinates_eq_basis_mod, map_sub, coordinates_eq_basis_mod, coordinates_eq_basis_mod, h, sub_self]
  have log_height_add_le_of_finrank_le : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply orbit_height
    rw [basis_coordinates_mod_add, basis_coordinates_mod_lift_1, basis_coordinates_mod_lift_1, basis_coordinates_mod_lift_1]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨basis_coordinates_mod b (Y * N') t, orbit_height _ _ (basis_coordinates_mod_lift_1 b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → mem_of_coordinate_extension w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← log_height_add_le_of_finrank_le, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : mem_of_coordinate_extension w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [log_height_add_le_of_finrank_le, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ mem_of_coordinate_extension w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have h_ne_zero_78 : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [h_ne_zero_78]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have h_loc_14487 : Nat.card (mem_of_coordinate_extension w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.integral_size_bound Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, h_ne_zero_78, h_loc_14487] at h
    unfold integral_size_bound
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.integral_size_bound Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let split_variable_equiv : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, h_ne_zero_78, Nat.card_zmod])
  let leibniz_defect_le_1 : K ≃ ZMod (w.integral_size_bound Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(split_variable_equiv.prodCongr leibniz_defect_le_1).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (split_variable_equiv.symm a) + (leibniz_defect_le_1.symm x).1) = f (s (split_variable_equiv.symm a') + (leibniz_defect_le_1.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def exists_bounded_degree_map (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.integral_size_bound Y N') ≃ mem_of_coordinate_extension w.D (Y * N') :=
  (T.smooth_chart_lift β N').choose

def galois_coordinate_lift (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : characteristic_locus → mem_of_coordinate_extension w.D (Y * N') :=
  fun o => T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o)

def galois_residue_coordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : characteristic_locus → mem_of_coordinate_extension w.D (Y * N') :=
  fun o => T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : characteristic_locus → 𝓞 L := w.conjugate_integer_family β (T.galois_coordinate_lift β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : characteristic_locus → 𝓞 L := w.conjugate_integer_family β (T.galois_residue_coordinates β N')

open Classical in
def upper_half_plane_quadruple (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : characteristic_locus → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def prime_ideal_extension_step (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def galois_integral_coordinate (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : characteristic_locus → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.upper_half_plane_quadruple β N' o

def Ari_100 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : characteristic_locus → ℤ := fun o =>
  ring_of_integers_encoding L (T.galois_integral_coordinate β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → characteristic_locus → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end PrimeIndexedIdealData

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
