module
public import P.WeierstrassBound_M21419

@[expose] public section

namespace Corollaries_1

private theorem primrec_pow : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_pointwise_add {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_pow_1 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec_pow.comp hf hg

private theorem primrec_max {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem primrec_weierstrass_parameter : Primrec weierstrass_degree_bound_2 := by
  show Primrec fun K => 7 * K + 160
  exact primrec_pointwise_add (primrec_mul (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem primrec_weierstrass_degree : Primrec weierstrass_count_bound_1 := by
  show Primrec fun K => 2 * weierstrass_count_threshold * weierstrass_degree_bound_2 K
  exact primrec_mul (Primrec.const _) primrec_weierstrass_parameter

private theorem primrec_weierstrass_index : Primrec weierstrass_height_cutoff := by
  show Primrec fun H => 7 * 9 ^ H
  exact primrec_mul (Primrec.const _) (primrec_pow_1 (Primrec.const _) Primrec.id)

private theorem primrec_weierstrass_data : Primrec curve_search_threshold := by
  show Primrec fun K => (weierstrass_height_cutoff (1 + weierstrass_bound * weierstrass_count_bound_1 K) + 1) ^ 2 *
    (weierstrass_count_bound_1 K + 1)
  exact primrec_mul
    (primrec_pow_1 (primrec_pointwise_add (primrec_weierstrass_index.comp (primrec_pointwise_add (Primrec.const _)
      (primrec_mul (Primrec.const _) primrec_weierstrass_degree))) (Primrec.const _))
      (Primrec.const _))
    (primrec_pointwise_add primrec_weierstrass_degree (Primrec.const _))

private theorem primrec_weierstrass_search_bound : Primrec weierstrass_search_bound := by
  show Primrec fun K => max weierstrass_threshold (curve_search_threshold K)
  exact primrec_max (Primrec.const _) primrec_weierstrass_data

private theorem primrec_weierstrass_bound : Primrec curve_degree_bound := by
  show Primrec fun K => 20 * 4 ^ (weierstrass_computability_index - 1) * weierstrass_degree_bound_2 K
  exact primrec_mul (Primrec.const _) primrec_weierstrass_parameter

private theorem primrec_weierstrass_parameter_1 : Primrec elliptic_complexity_bound := by
  unfold elliptic_complexity_bound
  exact primrec_max (Primrec.const _)
    (primrec_weierstrass_index.comp (primrec_mul (Primrec.const _) primrec_weierstrass_bound))

private theorem primrec_weierstrass_height : Primrec elliptic_height_bound := by
  show Primrec fun K => 2 * ((elliptic_complexity_bound K + 1) * (elliptic_complexity_bound K + 1) *
    (2 * 4 ^ elliptic_complexity_bound K)) + 1
  have h₁ : Primrec fun K => elliptic_complexity_bound K + 1 :=
    primrec_pointwise_add primrec_weierstrass_parameter_1 (Primrec.const _)
  exact primrec_pointwise_add (primrec_mul (Primrec.const _) (primrec_mul (primrec_mul h₁ h₁)
    (primrec_mul (Primrec.const _) (primrec_pow_1 (Primrec.const _)
      primrec_weierstrass_parameter_1)))) (Primrec.const _)

private theorem primrec_weierstrass_pair_bound : Primrec₂ curve_height_cutoff := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + weierstrass_bound) * weierstrass_search_bound p.1 + 1)
    (elliptic_height_bound p.1 ^ 2)
  exact primrec_max
    (primrec_pointwise_add (primrec_mul (primrec_mul (Primrec.const _)
      (primrec_pointwise_add Primrec.snd (Primrec.const _))) (primrec_weierstrass_search_bound.comp Primrec.fst))
      (Primrec.const _))
    (primrec_pow_1 (primrec_weierstrass_height.comp Primrec.fst) (Primrec.const _))

theorem primitive_recursive_bound_condition : weierstrass_finite_family_condition :=
  ⟨primrec_weierstrass_search_bound.to_comp, primrec_weierstrass_parameter_1.to_comp,
    primrec_weierstrass_height.to_comp, primrec_weierstrass_pair_bound.to_comp⟩

end Corollaries_1
