module
public import P.StableLiftOfPrimePowerWindow_M96912

@[expose] public section

namespace w_arith.V.Bounded_1.ExplicitInequalities_1

open AbcStatement_1 NumberField Height Module w_arith.V.EffectiveForm_1

def arithmetic_size_bound_4 (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def growth_envelope (G : ℕ → ℕ) : ℕ → ℕ := jump_1 (jump_1^[3] G)

def number_field_growth_function (G : ℕ → ℕ) : ℕ → ℕ := (growth_envelope G)^[99]

def number_field_degree_bound_3 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def height_bound_succ_pow_genus_succ (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (arithmetic_size_bound_4 d (number_field_degree_bound_3 E g d Δ B) + 1) ^ (g + 1)

def number_field_complexity_bound (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := height_bound_succ_pow_genus_succ (number_field_growth_function G) g d Δ B

def growth_envelope_condition (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m 0 f),
    height_index_condition g P T → invariant_family_height_bound g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Quo_100 g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | Specialises_1 P.x y ∧ ¬ Exceptional_1 (E g) (y ∘ T) ∧ P.projective_height_1 y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | Specialises_1 P.x y ∧ ¬ Exceptional_1 (E g) (y ∘ T) ∧ P.projective_height_1 y ≤ B}.ncard ≤
        K g d Δ B

end w_arith.V.Bounded_1.ExplicitInequalities_1
