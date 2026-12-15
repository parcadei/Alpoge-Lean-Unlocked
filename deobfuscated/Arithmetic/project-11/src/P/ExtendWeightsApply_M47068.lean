import P.IntegralPolynomialHeightMulLe_M70668
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open _root_.NumberField MvPolynomial NumberFieldCoordinates

section Field
variable {F : Type} [Field F] [NumberField F]

def infinite_place_label {d q : ℕ} (num : InfinitePlace F → Fin d) (h_loc_6440 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  h_loc_6440 (Function.invFun num ρ)

open Classical in
def infinite_place_coefficient {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem infinite_place_reindex_apply {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (h_loc_6440 : InfinitePlace F → Fin q) (w : InfinitePlace F) : infinite_place_label num h_loc_6440 (num w) = h_loc_6440 w := by
  unfold infinite_place_label
  rw [Function.leftInverse_invFun hnum w]

theorem extend_weights_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : infinite_place_coefficient num c (num
        w) i = c w i := by
  unfold infinite_place_coefficient
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem extend_weights_eq_zero {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : infinite_place_coefficient num c ρ i = 0 := by
  unfold infinite_place_coefficient
  rw [if_neg hρ]

theorem extend_weights_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (nor_101 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ infinite_place_coefficient num c ρ i ∧ infinite_place_coefficient num c ρ i ≤ 1 := by
  unfold infinite_place_coefficient
  split_ifs
  · exact ⟨nor_101 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def integral_matrix_specialization {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eva_110 : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F)
    (y' : fin_prod_bounded_multiindex N q (kappa5_1 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : polynomial_index_family_1 N q d (kappa5_1 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_loc_13883 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => eva_110 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_indexed_coordinate_poly {N q d r₁ : ℕ} (z : polynomial_index_family_1 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (indexed_coordinate_poly (𝓞 F) j) = eval_auxiliary_family (fun b i => z (polynomial_index_family_1.y b i)) j := by
  unfold indexed_coordinate_poly eval_auxiliary_family
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end ExplicitBounds_1.EffectiveSubspace_1
