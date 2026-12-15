module
public import P.LiftOfValuationAndNonresonance_M38405
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace theta_fixed_field_criterion
open Module

variable {g M : ℕ}

theorem period_translation_formula (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    eve_101 τ (q + q') = eve_101 τ q + eve_101 τ q' := by
  simp only [eve_101, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def characteristic_vector (a : IterateUpperBound g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem characteristic_vector_cast [NeZero (M ^ 2)] (a : IterateUpperBound g M) : (fun j => ((characteristic_vector a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [characteristic_vector]

section Group
variable {E H : Type} [Field E] [Algebra base_field E] [AddCommGroup H] (Θ : AdditiveFieldAction E H)

theorem zero_action_apply (y : E) : Θ.t 0 y = y := by
  have h := Θ.period_condition_add 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem eq_of_action_eq {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.period_condition_add b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem modular_matrix_criterion_3 : generic_point_condition := by
  classical
  intro local_measure_eq _ h_subset_62 _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz h_loc_6271
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have first_period_eq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, h_loc_3923, -, -⟩ := h_subset_62 g M hM τ hEven hτ E x hx z ev hz
  have hw : BoundedPowerSeriesSum τ x w ((σ : ℂ →ₐ[base_field] ℂ).comp ev) := (h_loc_3923 σ w).1 h_loc_6271
  obtain ⟨h_arg_25, -, h_loc_5859, -⟩ := h_subset_62 g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[base_field] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[base_field] E) := by
      obtain ⟨h_loc_19325, h_le_893⟩ := local_measure_eq E (IterateUpperBound g M) Θ
      obtain ⟨Fg, hFg⟩ := h_loc_19325 G
      have local_valuation_transfer_of_variable_family : Θ.subgroup_embedding_condition ⊥ (AlgHom.id base_field E) := fun y => by simp [zero_action_apply]
      obtain ⟨_, hrank, -⟩ := h_le_893 Fg E ⊥ G (AlgHom.id base_field E) Fg.val bot_le local_valuation_transfer_of_variable_family hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[base_field] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let polynomial_atlas_data : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra eva_108
      push_neg at eva_108
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (polynomial_atlas_data a)
      have key : ∀ a : G, ρ ≠ ι.comp (polynomial_atlas_data a) := fun a h => eva_108 a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (eq_of_action_eq Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have wed_100 := hT.value (characteristic_vector a) z ev hz
    rw [characteristic_vector_cast, ← ha] at wed_100
    obtain ⟨m, hm⟩ := (h_loc_5859 _).1 wed_100
    refine (hR (w - z)).2 ⟨fun j => characteristic_vector a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = eve_101 τ (fun j => (characteristic_vector a j : ℚ) / M) + eve_101 τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← period_translation_formula]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [characteristic_vector, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, h_ne_zero_496⟩ := (hR (w - z)).1 hΛ
    have wed_100 := hT.value n z ev hz
    have hzw : z + eve_101 τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at wed_100
    have h := DFunLike.congr_fun (h_arg_25 _ wed_100) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ h_ne_zero_496] at h
    exact h.symm

end theta_fixed_field_criterion
end w_arith.AbelianHeights_1.Dual
