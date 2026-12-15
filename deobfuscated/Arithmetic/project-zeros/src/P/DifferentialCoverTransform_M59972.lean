module
public import P.BasisCoordinatesMod_M45971
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field

section Ring
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)

theorem repr_lift_apply {q : ℕ} (x : mem_of_coordinate_extension D q) (j : D) : b.repr (exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  have h : exists_uniform_adjoint_residual_bound b x = b.equivFun.symm (fun c => ((x c).val : ℤ)) := by
    simp [exists_uniform_adjoint_residual_bound, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem basis_coordinates_mod_lift_1 {q : ℕ} [NeZero q] (x : mem_of_coordinate_extension D q) : basis_coordinates_mod b q (exists_uniform_adjoint_residual_bound b x) = x := by
  funext j
  simp [basis_coordinates_mod, repr_lift_apply]

theorem basis_coordinates_mod_add (q : ℕ) (s t : O) : basis_coordinates_mod b q (s + t) = basis_coordinates_mod b q s + basis_coordinates_mod b q t := by
  funext j
  simp [basis_coordinates_mod]

theorem basis_coordinates_mod_zero (q : ℕ) : basis_coordinates_mod b q 0 = 0 := by
  funext j
  simp [basis_coordinates_mod]

def coordinate_extension_add_hom (q : ℕ) : O →+ mem_of_coordinate_extension D q where
  toFun := basis_coordinates_mod b q
  map_zero' := basis_coordinates_mod_zero b q
  map_add' := basis_coordinates_mod_add b q

theorem coordinates_eq_basis_mod (q : ℕ) (t : O) : coordinate_extension_add_hom b q t = basis_coordinates_mod b q t := rfl

theorem coordinates_mod_eq_zero_iff (q : ℕ) (t : O) : basis_coordinates_mod b q t = 0 ↔ t ∈ Ideal.span {(q : O)} := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h j)
    choose f hf using hd
    refine Ideal.mem_span_singleton'.2 ⟨b.equivFun.symm f, ?_⟩
    have e : b.equivFun.symm f * (q : O) = (q : ℤ) • b.equivFun.symm f := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    rw [e]
    apply b.equivFun.injective
    funext j
    rw [map_zsmul, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]
    simp [hf j]
  · intro h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
    have e : y * (q : O) = (q : ℤ) • y := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    funext j
    show (((b.repr (y * (q : O))) j : ℤ) : ZMod q) = 0
    rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
    simp

theorem adjoint_residual_coordinate_eq {q : ℕ} [NeZero q] : Function.Injective (exists_uniform_adjoint_residual_bound b : mem_of_coordinate_extension D q → O) := by
  intro x y h
  have := congrArg (basis_coordinates_mod b q) h
  rwa [basis_coordinates_mod_lift_1, basis_coordinates_mod_lift_1] at this

theorem residual_coordinate_size_lt {q : ℕ} [NeZero q] (x : mem_of_coordinate_extension D q) : basis_coordinate_size b (exists_uniform_adjoint_residual_bound b x) < q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold basis_coordinate_size
  rw [Finset.sup_lt_iff (by simpa using hq)]
  intro j _
  show (b.repr (exists_uniform_adjoint_residual_bound b x) j).natAbs < q
  rw [repr_lift_apply, Int.natAbs_natCast]
  exact ZMod.val_lt (x j)

theorem abs_repr_le_basis_size (t : O) (j : D) : (|(b.repr t j : ℝ)|) ≤ basis_coordinate_size b t := by
  have h : (b.repr t j).natAbs ≤ basis_coordinate_size b t :=
    Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)
  have h' : ((b.repr t j).natAbs : ℝ) ≤ basis_coordinate_size b t := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

theorem basis_size_le_of_coordinates {r : ℝ} (hr : 0 ≤ r) {t : O} (h : ∀ j, (|(b.repr t j : ℝ)|) ≤ r) :
    (basis_coordinate_size b t : ℝ) ≤ r := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [basis_coordinate_size, Finset.univ_eq_empty, hr]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (b.repr t j).natAbs)
    rw [basis_coordinate_size, hj, Nat.cast_natAbs, Int.cast_abs]
    exact h j

end Ring

section NumberField
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem abs_norm_span_le_house_pow (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) ≤ NumberField.house (π : L) ^ Fintype.card D := by
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨σ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (π : L) σ
  have h2 : ‖σ (π : L)‖ ≤ NumberField.house (π : L) := NumberField.norm_embedding_le_house _ σ
  have h3 : (Ideal.absNorm (Ideal.span {π}) : ℝ) = ‖Algebra.norm ℚ (π : L)‖ := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, ← Rat.norm_cast_real,
      Rat.cast_intCast, Real.norm_eq_abs, Int.cast_abs]
  rw [h3, hd]
  calc ‖Algebra.norm ℚ (π : L)‖ ≤ ‖σ (π : L)‖ * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (π : L) * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (NumberField.house_nonneg _) _)
    _ = NumberField.house (π : L) ^ Module.finrank ℚ L := by
        rw [← pow_succ']; congr 1; omega

structure ResidueRepresentativeBound (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  card_le : (Fintype.card D : ℝ) ≤ c
  cover : ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
    ∀ j, (|b.repr y j| : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
  coeff_le_valuation_sum : ∀ (a : 𝓞 L) j, (|b.repr a j| : ℝ) ≤ c * NumberField.house (a : L)
  norm_embedding_le_mul_height_of_ne_zero : ∀ a : 𝓞 L, NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ)

namespace ResidueRepresentativeBound
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : ResidueRepresentativeBound b c)
include hb

theorem house_le_basis_coordinate_size (a : 𝓞 L) : NumberField.house (a : L) ≤ c ^ 2 * basis_coordinate_size b a := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hs : ∑ j, (|b.repr a j| : ℝ) ≤ Fintype.card D * (basis_coordinate_size b a : ℝ) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => (|b.repr a j| : ℝ)) (basis_coordinate_size b a)
      (fun j _ => by simpa using abs_repr_le_basis_size b a j)
    simpa [nsmul_eq_mul] using this
  calc NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ) := hb.norm_embedding_le_mul_height_of_ne_zero a
    _ ≤ c * (Fintype.card D * (basis_coordinate_size b a : ℝ)) := by gcongr
    _ ≤ c * (c * (basis_coordinate_size b a : ℝ)) := by gcongr; exact hb.card_le
    _ = c ^ 2 * basis_coordinate_size b a := by ring

theorem basis_size_le_house_mul (a : 𝓞 L) : (basis_coordinate_size b a : ℝ) ≤ c * NumberField.house (a : L) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  exact basis_size_le_of_coordinates b (mul_nonneg hc (NumberField.house_nonneg _)) (fun j => by
    simpa using hb.coeff_le_valuation_sum a j)

theorem basis_coordinate_size_mul_le (a t : 𝓞 L) :
    (basis_coordinate_size b (a * t) : ℝ) ≤ c ^ 3 * NumberField.house (a : L) * basis_coordinate_size b t := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  calc (basis_coordinate_size b (a * t) : ℝ) ≤ c * NumberField.house ((a * t : 𝓞 L) : L) := hb.basis_size_le_house_mul _
    _ ≤ c * (NumberField.house (a : L) * NumberField.house (t : L)) := by
        gcongr; push_cast; exact NumberField.house_mul_le _ _
    _ ≤ c * (NumberField.house (a : L) * (c ^ 2 * basis_coordinate_size b t)) := by
        gcongr
        · exact NumberField.house_nonneg _
        · exact hb.house_le_basis_coordinate_size t
    _ = c ^ 3 * NumberField.house (a : L) * basis_coordinate_size b t := by ring

theorem basis_coordinate_size_cubic_bound {π t z : 𝓞 L} {s : ℝ} (hπ : π ≠ 0)
    (hs : NumberField.house ((π : L)⁻¹) ≤ s) (h : π * t = z) :
    (basis_coordinate_size b t : ℝ) ≤ c ^ 3 * s * basis_coordinate_size b z := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hπ' : (π : L) ≠ 0 := by exact_mod_cast hπ
  have ht : (t : L) = (π : L)⁻¹ * (z : L) := by
    rw [← h]; push_cast; field_simp
  have hs0 : 0 ≤ s := le_trans (NumberField.house_nonneg _) hs
  calc (basis_coordinate_size b t : ℝ) ≤ c * NumberField.house (t : L) := hb.basis_size_le_house_mul t
    _ ≤ c * (s * (c ^ 2 * basis_coordinate_size b z)) := by
        gcongr
        rw [ht]
        calc NumberField.house ((π : L)⁻¹ * (z : L)) ≤ NumberField.house ((π : L)⁻¹) * NumberField.house (z : L) :=
              NumberField.house_mul_le _ _
          _ ≤ s * (c ^ 2 * basis_coordinate_size b z) :=
              mul_le_mul hs (hb.house_le_basis_coordinate_size z) (NumberField.house_nonneg _) hs0
    _ = c ^ 3 * s * basis_coordinate_size b z := by ring

theorem differential_cover_transform {𝔞 : Ideal (𝓞 L)} (depth_mul_dist_le : 𝔞 ≠ ⊥) :
    ∃ rep : 𝓞 L ⧸ 𝔞 → 𝓞 L, (∀ r, Ideal.Quotient.mk 𝔞 (rep r) = r) ∧
      ∀ r, (basis_coordinate_size b (rep r) : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hr : ∀ r : 𝓞 L ⧸ 𝔞, ∃ y : 𝓞 L, Ideal.Quotient.mk 𝔞 y = r ∧
      (basis_coordinate_size b y : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hxy, hy⟩ := hb.cover 𝔞 depth_mul_dist_le x
    refine ⟨y, (Ideal.Quotient.eq.2 hxy).symm, ?_⟩
    exact basis_size_le_of_coordinates b (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun j => by simpa using hy j)
  choose rep h1 h2 using hr
  exact ⟨rep, h1, h2⟩

end ResidueRepresentativeBound
end NumberField

end com_125.Field
