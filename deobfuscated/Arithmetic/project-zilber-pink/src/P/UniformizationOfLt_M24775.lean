module
public import P.ExistsCommonCoordinateIndexing_M92860
public import P.UniformBasisCoordinates_M00621

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

namespace ResidueFieldReduction

abbrev coordinate_family_criterion : Type :=
  ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D G.is_conjugate_at_level × (Fin G.N → mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : coordinate_family_criterion G →+ mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) × split_index_type G k × split_fiber_type G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_surjective_1 (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, pair_eq_code_of_equality, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then pair_eq_code_of_equality ⟨i, h⟩ else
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

theorem uniformization_of_lt {a : ℕ} (ha : a < G.n) : siegel_uniformization_1 (G.X a) := by
  let f : coordinate_family_criterion G →+ mem_of_coordinate_extension D (G.MonotoneOrbitBounds a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem remainder_uniformization : siegel_uniformization_1 G.R := by
  let f : coordinate_family_criterion G →+ mem_of_coordinate_extension D G.is_conjugate_at_level :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem local_coordinate_family_apply {k j : ℕ} (h : j < k) : G.integral_coordinate_family k j = fun ω => exists_uniform_adjoint_residual_bound b (G.X j ω) := by
  rw [IntegralBasisPrimeParameters.integral_coordinate_family, if_pos h]

theorem integral_coordinate_of_ge {k j : ℕ} (h : ¬ j < k) : G.integral_coordinate_family k j = G.exi_138 j := by
  rw [IntegralBasisPrimeParameters.integral_coordinate_family, if_neg h]

theorem prime_coordinate_apply (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.integral_prime_coordinate c₀ k j = fun ω => exists_uniform_adjoint_residual_bound b (G.X j ω) := by
  rw [IntegralBasisPrimeParameters.integral_prime_coordinate, if_pos h]

theorem integral_prime_coordinate_small (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.integral_prime_coordinate c₀ k j = G.small (G.witt_root_polynomial_bounds c₀) j := by
  rw [IntegralBasisPrimeParameters.integral_prime_coordinate, if_neg h, if_neg h']

theorem integral_prime_coordinate_last (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.integral_prime_coordinate c₀ k G.n = fun ω => exists_uniform_adjoint_residual_bound b (G.R ω) := by
  rw [IntegralBasisPrimeParameters.integral_prime_coordinate, if_neg h, if_pos rfl]

theorem split_residue_coordinates_inl {k : ℕ} (a : Fin k) : split_residue_coordinates G k (.inl a) = G.X a := by
  funext ω
  show basis_coordinates_mod b (G.MonotoneOrbitBounds a) (G.integral_coordinate_family k a ω) = G.X a ω
  rw [local_coordinate_family_apply G a.2]
  exact basis_coordinates_mod_lift_1 b _

theorem shifted_split_residue_inl (c₀ : ℤ) {k : ℕ} (a : Fin k) : split_integral_residue_coordinates G c₀ k (.inl a) = G.X a := by
  funext ω
  show basis_coordinates_mod b (G.MonotoneOrbitBounds a) (G.integral_prime_coordinate c₀ k a ω) = G.X a ω
  rw [prime_coordinate_apply G c₀ a.2]
  exact basis_coordinates_mod_lift_1 b _

theorem observable_basis_coordinates_mod {Γ : Type} {q : ℕ} {V : characteristic_locus → 𝓞 L} {Z : characteristic_locus → Γ} (h : observable_relation V Z) :
    observable_relation (fun ω => basis_coordinates_mod b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem uniform_basis_coordinates_reduce {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : characteristic_locus → 𝓞 L}
    (hV : siegel_uniformization_1 (fun ω => basis_coordinates_mod b q (V ω))) : siegel_uniformization_1 (fun ω => basis_coordinates_mod b q' (V ω)) := by
  subst h
  exact hV

theorem basis_coordinates_mod_compatible {q q' : ℕ} (h : q = q') (t : 𝓞 L) : exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b q t) = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b q' t) := by
  subst h
  rfl

theorem integral_family_observable_high {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    observable_relation (G.integral_coordinate_family k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [integral_coordinate_of_ge G (by omega)]
  intro ω ω' e
  refine G.observable_tail_relation (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem prime_coordinate_observable_high (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    observable_relation (G.integral_prime_coordinate c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, integral_prime_coordinate_last G c₀ (by omega)]
    intro ω ω' e
    show exists_uniform_adjoint_residual_bound b (G.R ω) = exists_uniform_adjoint_residual_bound b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [integral_prime_coordinate_small G c₀ (by omega) ht]
    intro ω ω' e
    refine G.small_observable_relation c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem scale_product_pos : 0 < G.S * G.u * G.B₀ * G.is_conjugate_at_level :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.base_bound_pos)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem orbit_bound_le_scaled_product (i : ℕ) : G.MonotoneOrbitBounds i ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.is_conjugate_at_level
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem base_product_le_scaled_product : G.B₀ * G.is_conjugate_at_level ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.is_conjugate_at_level = 1 * 1 * G.B₀ * G.is_conjugate_at_level := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem coordinate_card_le_scale_pow (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds a.1)) ≤
      (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (mem_of_coordinate_extension D (G.MonotoneOrbitBounds a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (orbit_bound_le_scaled_product G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem coordinate_extension_card_le :
    Fintype.card (mem_of_coordinate_extension D G.B₀) * Fintype.card (mem_of_coordinate_extension D G.is_conjugate_at_level) ≤ (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (base_product_le_scaled_product G) _

end ResidueFieldReduction

theorem uniformization_extend_coordinate {k : ℕ} (hk : k < G.n) : siegel_uniformization_1 (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective (ResidueFieldReduction.proj G k hk) (ResidueFieldReduction.proj_surjective_1 G k hk))

theorem split_inl_related_low {k : ℕ} (hk : k < G.n) (a : Fin k) : observable_relation (split_residue_coordinates G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [ResidueFieldReduction.split_residue_coordinates_inl]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem shifted_split_inl_related_low (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    observable_relation (split_integral_residue_coordinates G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [ResidueFieldReduction.shifted_split_residue_inl]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem split_inr_related_high {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : observable_relation (split_residue_coordinates G k (.inr j)) (high G k) := by
  unfold split_residue_coordinates
  exact ResidueFieldReduction.observable_basis_coordinates_mod (ResidueFieldReduction.integral_family_observable_high G hk j)

theorem shifted_split_inr_related_high (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    observable_relation (split_integral_residue_coordinates G c₀ k (.inr j)) (high G k) := by
  unfold split_integral_residue_coordinates
  exact ResidueFieldReduction.observable_basis_coordinates_mod (ResidueFieldReduction.prime_coordinate_observable_high G c₀ hk j)

theorem split_residue_uniformization {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : siegel_uniformization_1 (split_residue_coordinates G k γ) := by
  rcases γ with a | j
  · rw [ResidueFieldReduction.split_residue_coordinates_inl]
    exact ResidueFieldReduction.uniformization_of_lt G (by have := a.2; omega)
  · have hj := j.2
    show siegel_uniformization_1 (fun ω => basis_coordinates_mod b (G.M (k + 1 + j)) (G.integral_coordinate_family k (k + 1 + j) ω))
    rw [ResidueFieldReduction.integral_coordinate_of_ge G (by omega)]
    exact G.uniform_basis_coordinates (by omega)

theorem shifted_split_residue_uniformization {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    siegel_uniformization_1 (split_integral_residue_coordinates G c₀ k γ) := by
  rcases γ with a | j
  · rw [ResidueFieldReduction.shifted_split_residue_inl]
    exact ResidueFieldReduction.uniformization_of_lt G (by have := a.2; omega)
  · have hj := j.2
    unfold split_integral_residue_coordinates
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine ResidueFieldReduction.uniform_basis_coordinates_reduce (q := G.MonotoneOrbitBounds (k + 1 + j)) (by simp [split_index, exists_common_coordinate_indexing, ht]) ?_
      show siegel_uniformization_1 (fun ω => basis_coordinates_mod b (G.MonotoneOrbitBounds (k + 1 + j)) (G.integral_prime_coordinate c₀ k (k + 1 + j) ω))
      rw [ResidueFieldReduction.integral_prime_coordinate_small G c₀ (by omega) (by omega)]
      exact G.small_basis_coordinates_mod hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine ResidueFieldReduction.uniform_basis_coordinates_reduce (q :=           G.is_conjugate_at_level) (by simp [split_index, exists_common_coordinate_indexing, ht]) ?_
      show siegel_uniformization_1 (fun ω => basis_coordinates_mod b G.is_conjugate_at_level (G.integral_prime_coordinate c₀ k (k + 1 + j) ω))
      rw [hn, ResidueFieldReduction.integral_prime_coordinate_last G c₀ (by       omega)]
      simp only [basis_coordinates_mod_lift_1]
      exact ResidueFieldReduction.remainder_uniformization G

theorem integral_coordinate_skip_index {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => exists_uniform_adjoint_residual_bound b (split_residue_coordinates G k γ ω)) = G.integral_coordinate_family k (exists_common_coordinate_indexing G k γ) := by
  rcases γ with a | j
  · funext ω
    show exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds a) (G.integral_coordinate_family k a ω)) = G.integral_coordinate_family k a ω
    rw [ResidueFieldReduction.local_coordinate_family_apply G a.2]
    exact congrArg (exists_uniform_adjoint_residual_bound b) (basis_coordinates_mod_lift_1 b _)
  · have hj := j.2
    show (fun ω => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M (k + 1 + j)) (G.integral_coordinate_family k (k + 1 + j) ω))) = G.integral_coordinate_family k (k + 1 + j)
    rw [ResidueFieldReduction.integral_coordinate_of_ge G (by omega)]
    exact G.reconstruct_basis_coordinates_mod (by omega)

theorem prime_coordinate_skip_index {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => exists_uniform_adjoint_residual_bound b (split_integral_residue_coordinates G c₀ k γ ω)) = G.integral_prime_coordinate c₀ k (exists_common_coordinate_indexing G k γ) := by
  rcases γ with a | j
  · funext ω
    show exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds a) (G.integral_prime_coordinate c₀ k a ω)) = G.integral_prime_coordinate c₀ k a ω
    rw [ResidueFieldReduction.prime_coordinate_apply G c₀ a.2]
    exact congrArg (exists_uniform_adjoint_residual_bound b) (basis_coordinates_mod_lift_1 b _)
  · have hj := j.2
    funext ω
    show exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (split_index G k (.inr j)) (G.integral_prime_coordinate c₀ k (k + 1 + j) ω)) = G.integral_prime_coordinate c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [ResidueFieldReduction.basis_coordinates_mod_compatible (q' := G.MonotoneOrbitBounds (k + 1 + j)) (by simp [split_index, ht]),
        ResidueFieldReduction.integral_prime_coordinate_small G c₀ (by omega) (by omega)]
      exact congrFun (G.small_set_preimage hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [ResidueFieldReduction.basis_coordinates_mod_compatible (q' := G.is_conjugate_at_level)  (by simp [split_index, ht]), hn,
        ResidueFieldReduction.integral_prime_coordinate_last G c₀ (by omega)]
      exact congrArg (exists_uniform_adjoint_residual_bound b) (basis_coordinates_mod_lift_1 b (G.R ω))

theorem card_split_index_le (k : ℕ) :
    Fintype.card (split_index_type G k) ≤ (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (ResidueFieldReduction.coordinate_card_le_scale_pow G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (ResidueFieldReduction.scale_product_pos G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem card_split_fiber_le (k : ℕ) :
    Fintype.card (split_fiber_type G k) ≤ (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := ResidueFieldReduction.coordinate_card_le_scale_pow G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ Fintype.card D := Nat.mul_le_mul hA (ResidueFieldReduction.coordinate_extension_card_le G)
    _ = (G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (ResidueFieldReduction.scale_product_pos G) (Nat.mul_le_mul_left _ (by omega))

end com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1
