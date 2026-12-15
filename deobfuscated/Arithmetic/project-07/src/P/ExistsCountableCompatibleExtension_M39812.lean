module
public import P.CurveFunctionFieldTensorSelfIsDomain_M90408

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open scoped TensorProduct

namespace exists_tensor_fraction_derivation

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def fraction_derivation_term (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem algebra_map_rat_func_ne_zero {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem fraction_derivation_well_defined (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : fraction_derivation_term δ a s = fraction_derivation_term δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold fraction_derivation_term
  rw [div_eq_div_iff (pow_ne_zero 2 (algebra_map_rat_func_ne_zero hs)) (pow_ne_zero 2 (algebra_map_rat_func_ne_zero ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def exists_countable_compatible_extension (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  fraction_derivation_term δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem fraction_derivation_apply (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    exists_countable_compatible_extension δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = fraction_derivation_term δ a s := by
  unfold exists_countable_compatible_extension
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (algebra_map_rat_func_ne_zero hp2) (algebra_map_rat_func_ne_zero hs)] at hp
  apply fraction_derivation_well_defined δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem extension_algebra_map (δ : Derivation k A A) (a : A) :
    exists_countable_compatible_extension δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := fraction_derivation_apply δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [fraction_derivation_term]

theorem compatible_extension_add (δ : Derivation k A A) (x y : FractionRing A) :
    exists_countable_compatible_extension δ (x + y) = exists_countable_compatible_extension δ x + exists_countable_compatible_extension δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebra_map_rat_func_ne_zero hs
  have ht' := algebra_map_rat_func_ne_zero ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, fraction_derivation_apply δ (mul_ne_zero hs ht), fraction_derivation_apply δ hs, fraction_derivation_apply δ ht]
  unfold fraction_derivation_term
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem extended_derivation_product_rule (δ : Derivation k A A) (x y : FractionRing A) :
    exists_countable_compatible_extension δ (x * y) = x * exists_countable_compatible_extension δ y + y * exists_countable_compatible_extension δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebra_map_rat_func_ne_zero hs
  have ht' := algebra_map_rat_func_ne_zero ht
  have height_bound_prod : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [height_bound_prod, fraction_derivation_apply δ (mul_ne_zero hs ht), fraction_derivation_apply δ hs, fraction_derivation_apply δ ht]
  unfold fraction_derivation_term
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem fraction_derivation_smul (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    exists_countable_compatible_extension δ (c • x) = c • exists_countable_compatible_extension δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), extended_derivation_product_rule,
    extension_algebra_map, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def fraction_ring_derivation (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := exists_countable_compatible_extension δ, map_add' := compatible_extension_add δ, map_smul' := fraction_derivation_smul δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using extended_derivation_product_rule δ x y

theorem fraction_ring_derivation_algebra_map (δ : Derivation k A A) (a : A) :
    fraction_ring_derivation δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  extension_algebra_map δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def laurent_series_base_change_1 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem laurent_base_change_tmul (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    laurent_series_base_change_1 D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [laurent_series_base_change_1]

theorem laurent_base_change_mul (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    laurent_series_base_change_1 D₁ D₂ (u * v) = u * laurent_series_base_change_1 D₁ D₂ v + v * laurent_series_base_change_1 D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ finite_index_system_data h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, laurent_base_change_tmul, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def tensor_derivation (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (laurent_series_base_change_1 D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using laurent_base_change_mul D₁ D₂ u v

end Tensor

end exists_tensor_fraction_derivation

open exists_tensor_fraction_derivation in
theorem tensor_fraction_derivation_exists : exists_tensor_fraction_derivation := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨fraction_ring_derivation (tensor_derivation D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [fraction_ring_derivation_algebra_map]
    simp [tensor_derivation, laurent_base_change_tmul]
  · rw [fraction_ring_derivation_algebra_map]
    simp [tensor_derivation, laurent_base_change_tmul]

end w_arith.tower_pairing_criterion
