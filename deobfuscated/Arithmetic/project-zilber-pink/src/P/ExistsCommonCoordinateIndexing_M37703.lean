module
public import P.AuxiliarySizeBounds_M63914
public import P.ExistsResidueCoordinateApproximation_M26297

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125
namespace ArithmeticGaloisAction_1
open Ari_102 Ari_102.PrimeLocalAnalysis PrimeBoundParameters

variable (L : PrimeBoundParameters)
theorem event_measure_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem prime_pow_ne_zero_2 (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem loc_adjoint_residual {m : ℕ} [NeZero m] {Y : characteristic_locus → ZMod m} (h : siegel_uniformization_1 Y) : Loc (exists_uniform_adjoint_residual_bound Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem observable_derivation_residue {Γ : Type} {m : ℕ} {V : characteristic_locus → ℤ} {Z : characteristic_locus → Γ} (h : observable_relation V Z) : observable_relation (derivation_residue_set m V) Z :=
  fun ω ω' e => by simp only [derivation_residue_set, h ω ω' e]

theorem uniform_derivation_residue_reduce {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : characteristic_locus → ℤ} (hV : siegel_uniformization_1 (derivation_residue_set m V)) :
    siegel_uniformization_1 (derivation_residue_set m' V) := by
  subst h
  exact hV

theorem residue_reconstruction_of_refinement {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : characteristic_locus → ℤ} (hV : exists_uniform_adjoint_residual_bound (derivation_residue_set m V) = V) :
    exists_uniform_adjoint_residual_bound (derivation_residue_set m' V) = V := by
  subst h
  exact hV

abbrev invariant_pair_family : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def weight_lt_of_boundary_bound (ω : characteristic_locus) : (invariant_pair_family L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))

abbrev split_index_type (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev split_fiber_type (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : characteristic_locus) : (split_index_type L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : characteristic_locus) : (split_fiber_type L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (invariant_pair_family L) →+ ZMod (L.MonotoneOrbitBounds k) × (split_index_type L) k × (split_fiber_type L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_surjective_1 (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, pair_eq_code_of_equality, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then pair_eq_code_of_equality ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have eva_108 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne eva_108, a.2]
  · funext a
    have eva_108 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne eva_108, h2, a.2]

theorem uniformization_extend_coordinate (k : ℕ) (hk : k < L.n) :
    siegel_uniformization_1 (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective ((proj L) k hk) ((proj_surjective_1 L) k hk))

theorem uniformization_of_lt {a : ℕ} (ha : a < L.n) : siegel_uniformization_1 (L.X a) := by
  let f : (invariant_pair_family L) →+ ZMod (L.MonotoneOrbitBounds a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem remainder_uniformization : siegel_uniformization_1 L.R := by
  let f : (invariant_pair_family L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem prime_power_le_exp {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} {t : Tow_100 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have exh_100 : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have lie_bracket_eq_zero_of_ne : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem card_split_index_le (k : ℕ) :
    Fintype.card ((split_index_type L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem card_split_fiber_le (k : ℕ) :
    Fintype.card ((split_fiber_type L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def exists_common_coordinate_indexing (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem coordinate_embedding_ne_pivot (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((exists_common_coordinate_indexing L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [exists_common_coordinate_indexing, Sum.elim_inl]; omega
  · simp only [exists_common_coordinate_indexing, Sum.elim_inr]; omega

theorem coordinate_embedding_injective (k : ℕ) (hk : k < L.n) : Function.Injective ((exists_common_coordinate_indexing L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [exists_common_coordinate_indexing, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem residual_eq_hybrid (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, characteristic_locus → ZMod (Q β)) (hyb : ℕ → characteristic_locus → ℤ) (hU : ∀ β, exists_uniform_adjoint_residual_bound (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : characteristic_locus → Fin (L.n + 1) → ZMod m) (hE : siegel_uniformization_1 E) {r : ℝ}
    (hpr : thi_100 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ derivation_residue_set m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → characteristic_locus → ZMod m, siegel_uniformization_1 (fun ω β => E' β ω) ∧
      ∀ β, thi_100 (fun ω => E' β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((exists_common_coordinate_indexing L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (exists_common_coordinate_indexing L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (prime_condition_of_surjective f ((coordinate_embedding_injective L) k hk).surjective_comp_right)
  · refine le_trans (event_measure_mono fun ω h => ⟨(exists_common_coordinate_indexing L) k hk β, (coordinate_embedding_ne_pivot L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def split_coordinate_depth (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.MonotoneOrbitBounds a) (fun b => L.M (k + 1 + b))

def split_residue_coordinates (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → characteristic_locus → ZMod ((split_coordinate_depth L) k β)
  | .inl a => L.X a
  | .inr b => derivation_residue_set _ (L.exi_138 (k + 1 + b))

theorem split_coordinate_depth_ne_zero (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((split_coordinate_depth L) k β) := by
  rcases β with a | b
  · exact (prime_pow_ne_zero_2 L) _
  · exact (prime_pow_ne_zero_2 L) _

theorem integral_coordinate_skip_index (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    exists_uniform_adjoint_residual_bound ((split_residue_coordinates L) k β) = L.integral_coordinate_family k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.integral_coordinate_family k (k + 1 + b) = L.exi_138 (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [split_residue_coordinates, Sum.elim_inr, e]
    exact L.reconstruct_basis_coordinates_mod (by omega)

def split_index (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.MonotoneOrbitBounds a) (fun b => if k + 1 + b < L.n then L.MonotoneOrbitBounds (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def split_integral_residue_coordinates (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → characteristic_locus → ZMod ((split_index L) k β)
  | .inl a => L.X a
  | .inr b => derivation_residue_set _ (L.integral_prime_coordinate c k (k + 1 + b))

theorem split_index_ne_zero (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((split_index L) k β) := by
  rcases β with a | b
  · exact (prime_pow_ne_zero_2 L) _
  · simp only [split_index, Sum.elim_inr]
    split_ifs
    · exact (prime_pow_ne_zero_2 L) _
    · exact (prime_pow_ne_zero_2 L) _

theorem derivation_residue_section : derivation_residue_set ((L.q₀ : ℕ) ^ L.b₁) (exists_uniform_adjoint_residual_bound L.R) = L.R := by
  funext ω
  simp [derivation_residue_set, exists_uniform_adjoint_residual_bound]

theorem prime_coordinate_skip_index {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    exists_uniform_adjoint_residual_bound ((split_integral_residue_coordinates L) c k β) = L.integral_prime_coordinate c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (split_index_ne_zero L) k (.inr b)
    simp only [split_integral_residue_coordinates, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.integral_prime_coordinate c k (k + 1 + (b : ℕ)) = L.small (L.witt_root_polynomial_bounds c) (k + 1 + b) := by
        simp only [integral_prime_coordinate]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact residue_reconstruction_of_refinement (by simp [split_index, h]) (L.small_set_preimage hc h)
    · have e : L.integral_prime_coordinate c k (k + 1 + (b : ℕ)) = exists_uniform_adjoint_residual_bound L.R := by
        simp only [integral_prime_coordinate]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine residue_reconstruction_of_refinement (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [split_index, h]) ?_
      rw [(derivation_residue_section L)]


theorem integral_prime_coordinate_small (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.integral_prime_coordinate c k j = L.small (L.witt_root_polynomial_bounds c) j := by
  simp only [integral_prime_coordinate]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem integral_prime_coordinate_last (c : ℤ) {k : ℕ} (hk : k < L.n) : L.integral_prime_coordinate c k L.n = exists_uniform_adjoint_residual_bound L.R := by
  unfold integral_prime_coordinate
  simp [show ¬ (L.n < k) by omega]

theorem prime_pow_mul_scale_le {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} {t : Tow_100 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.prime_power_scale_le (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem scale_le_prime_power {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} {t : Tow_100 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.scaled_product_le_1.trans ?_, (prime_power_le_exp L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem prime_power_scale_error_le {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} {t : Tow_100 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ tangent_size_one_of_height_axioms (by have := L.residue_eq_2; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.exists_uniform_witt_lifts P hP
  have hu := hF.residue_condition
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end ArithmeticGaloisAction_1
end com_125
