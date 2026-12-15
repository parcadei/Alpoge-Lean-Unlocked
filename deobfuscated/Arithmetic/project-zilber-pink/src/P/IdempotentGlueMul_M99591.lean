module
public import P.CardFilterCoordinate_M37818

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace com_125.Field
namespace IdealEstimates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def specialize_extra_variable (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b x), optional_coordinate_row Ω x)

def adjusted_uniformizer (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def integral_basis_combination (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def idempotent_glue_mul (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  integral_basis_combination b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (integral_basis_combination b Ω r.2))

def normalize_residue_exponents {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def integral_residue_coordinates {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def integral_coordinate_lift_2 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : mem_of_coordinate_extension D q) : 𝓞 L :=
  adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b x - idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω x))

namespace NumberFieldIdeal_2

theorem quotient_mul_cancel {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : adjusted_uniformizer π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold adjusted_uniformizer
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem basis_repr_equiv_fun_symm (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem basis_coordinates_roundtrip {polynomial_ideal_point_set_condition : ℕ} [NeZero polynomial_ideal_point_set_condition] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (wed_100 : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < polynomial_ideal_point_set_condition) : exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b polynomial_ideal_point_set_condition v) = v := by
  apply b.ext_elem
  intro j
  rw [repr_lift_apply]
  show (((b.repr v j : ℤ) : ZMod polynomial_ideal_point_set_condition).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (wed_100 j).1 (wed_100 j).2

theorem glued_representative_coordinate_bounds (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (h_le_2995 : ∀ r, basis_coordinate_size b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (idempotent_glue_mul b 𝔫 rep Ω r) j ∧
      b.repr (idempotent_glue_mul b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (idempotent_glue_mul b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (integral_basis_combination b Ω r.2))) j := by
    unfold idempotent_glue_mul
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold integral_basis_combination
    rw [basis_repr_equiv_fun_symm]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (integral_basis_combination b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (integral_basis_combination b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (h_le_2995 _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (integral_basis_combination b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end NumberFieldIdeal_2

theorem bounded_residue_representative_estimate (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (h_arg_11354 : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (h_le_2995 : ∀ r, basis_coordinate_size b (rep r) ≤ t) {Ω : ℕ} (h_mem_2487 : 1 ≤ Ω) {q polynomial_ideal_point_set_condition : ℕ} [NeZero q] [NeZero polynomial_ideal_point_set_condition]
    (x : mem_of_coordinate_extension D q) (y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition) (hw : exists_uniform_adjoint_residual_bound b (x - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b y)) = combine_integral_coordinates b π x y) :
    integral_residue_coordinates (specialize_extra_variable b 𝔫 Ω (x - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b y))) = int_100 b π 𝔫 Ω x y ∧
      normalize_residue_exponents (int_100 b π 𝔫 Ω x y) = specialize_extra_variable b 𝔫 Ω (x - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b y)) ∧
      y + basis_coordinates_mod b polynomial_ideal_point_set_condition (integral_coordinate_lift_2 b 𝔫 rep Ω π (x - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b y))) =
        basis_coordinates_mod b polynomial_ideal_point_set_condition (adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b x - idempotent_glue_mul b 𝔫 rep Ω (normalize_residue_exponents (int_100 b π 𝔫 Ω x y)))) ∧
      (residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y) →
        basis_coordinates_mod b q (idempotent_glue_mul b 𝔫 rep Ω (normalize_residue_exponents (int_100 b π 𝔫 Ω x y)) +
          π * exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b polynomial_ideal_point_set_condition (adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b x - idempotent_glue_mul b 𝔫 rep Ω (normalize_residue_exponents (int_100 b π 𝔫 Ω x y)))))) = x) := by
  set X := x - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b y)
  have h_loc_21766 : exists_uniform_adjoint_residual_bound b X = combine_integral_coordinates b π x y := hw
  have h_loc_13535 : ∀ j, b.repr (combine_integral_coordinates b π x y) j = ((X j).val : ℤ) := fun j => by rw [← h_loc_21766, repr_lift_apply]
  have h1 : integral_residue_coordinates (specialize_extra_variable b 𝔫 Ω X) = int_100 b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (combine_integral_coordinates b π x y) j / Ω
      rw [h_loc_13535 j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b X) = Ideal.Quotient.mk 𝔫 (combine_integral_coordinates b π x y)
      rw [h_loc_21766]
  have h2 : normalize_residue_exponents (int_100 b π 𝔫 Ω x y) = specialize_extra_variable b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have h_loc_16502 : Ideal.Quotient.mk 𝔫 (idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b X) := by
    simp only [idempotent_glue_mul, specialize_extra_variable, map_add, hrep]
    abel
  have hdvd : exists_uniform_adjoint_residual_bound b X - idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X) ∈ Ideal.span {π} :=
    h_arg_11354 (Ideal.Quotient.eq.mp h_loc_16502.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : integral_coordinate_lift_2 b 𝔫 rep Ω π X = w := by
    show adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b X - idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X)) = w
    rw [hw', NumberFieldIdeal_2.quotient_mul_cancel hπ]
  have hx : exists_uniform_adjoint_residual_bound b x - idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X) = π * (w + exists_uniform_adjoint_residual_bound b y) := by
    rw [mul_add, ← hw', h_loc_21766]
    simp only [combine_integral_coordinates]
    ring
  have hx' : idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X) + π * (w + exists_uniform_adjoint_residual_bound b y) = exists_uniform_adjoint_residual_bound b x := by
    rw [← hx]
    ring
  have hD : adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b x - idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X)) = w + exists_uniform_adjoint_residual_bound b y := by
    rw [hx, NumberFieldIdeal_2.quotient_mul_cancel hπ]
  have hcell : ∀ j, (Ω : ℤ) * (int_100 b π 𝔫 Ω x y).1 j - t ≤ b.repr (idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X)) j ∧
      b.repr (idempotent_glue_mul b 𝔫 rep Ω (specialize_extra_variable b 𝔫 Ω X)) j < (Ω : ℤ) * (int_100 b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (int_100 b π 𝔫 Ω x y).1 j = (((specialize_extra_variable b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (combine_integral_coordinates b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [h_loc_13535 j]
      norm_cast
    have hn := NumberFieldIdeal_2.glued_representative_coordinate_bounds b 𝔫 h_le_2995 Ω (specialize_extra_variable b 𝔫 Ω X) j
    have h_loc_12475 : (1 : ℤ) ≤ Ω := by exact_mod_cast h_mem_2487
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, basis_coordinates_mod_add, basis_coordinates_mod_lift_1, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, NumberFieldIdeal_2.basis_coordinates_roundtrip b _ hmem, hx', basis_coordinates_mod_lift_1]

end IdealEstimates
end com_125.Field
