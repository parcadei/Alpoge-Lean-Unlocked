module

public import P.PadicConditionOfAuxiliarySizeBounds_M07138

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : com_125.FlatUltrafilterModel}

def finite_place_sum_perm_le {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → Inv_100 w Γ) : Inv_100 w Γ :=
  (Finset.univ.toList.map F).foldr add exists_bounded_local_ideal_expansion

private theorem padic_coefficient_condition_comp_equiv {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : padic_coefficient_condition f) (g : Δ ≃ Δ') : padic_coefficient_condition (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

private theorem padic_condition_of_surjective_1 {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : padic_coefficient_condition f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem padic_coefficient_proj {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    padic_coefficient_condition (proj (Q := Q) α) := by
  show padic_coefficient_condition (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine padic_condition_of_surjective_1 _ fun c => ⟨Pi.single α c, by simp⟩

def lower_endpoint_residue {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.box_place_index a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem padic_condition_of_size_bounds {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q) (π : Pl) : padic_coefficient_condition (lower_endpoint_residue e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) = Q (e.lo π) / a := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.lo]
  have height_linear_forms_le : e.skew_adjoint_of_hermitian_contraction a Q (e.up π) = a * Q (e.up π) := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]
  have eva_108 : e.lo π ≠ e.up π := by simp [endpoint_order_condition.up, endpoint_order_condition.lo]
  have hdvd : a ∣ e.skew_adjoint_of_hermitian_contraction a Q (e.up π) := height_linear_forms_le ▸ dvd_mul_right a _
  let h : Box (e.skew_adjoint_of_hermitian_contraction a Q) →+ ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.skew_adjoint_of_hermitian_contraction a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.skew_adjoint_of_hermitian_contraction a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))), ?_⟩
    simp [h, eva_108, eva_108.symm]
  let symmetric_shear_conjugation : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective symmetric_shear_conjugation := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu wed_100
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [symmetric_shear_conjugation, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective symmetric_shear_conjugation := (Fintype.bijective_iff_injective_and_card symmetric_shear_conjugation).2 ⟨hinj, hcard⟩
  have h_loc_24996 : lower_endpoint_residue e (Q := Q) a π = Equiv.ofBijective symmetric_shear_conjugation hbij ∘ h := by
    funext X
    simp only [lower_endpoint_residue, endpoint_order_condition.box_place_index, Function.comp_apply, Equiv.ofBijective_apply, symmetric_shear_conjugation, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [h_loc_24996]
  exact padic_coefficient_condition_comp_equiv (padic_condition_of_surjective_1 h hs) _

def box_index_data {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q) (J' : ∀ α, Inv_100 w (ZMod (e.skew_adjoint_of_hermitian_contraction a Q α)))
    (h_loc_19163 : ∀ π, Inv_100 w (ZMod (Q (e.lo π)))) : Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a Q)) :=
  add (finite_place_sum_perm_le fun π => add (exi_108 (proj (e.up π)) (padic_coefficient_proj _) (J' (e.up π)))
      (exi_108 (lower_endpoint_residue e a π) (padic_condition_of_size_bounds e ha π) (h_loc_19163 π)))
    (finite_place_sum_perm_le fun i => exi_108 (proj (e (Sum.inr i))) (padic_coefficient_proj _) (J' (e (Sum.inr i))))

open Classical in
def weighted_split_condition (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) {k : ℕ} (ν : Fin k → ℤ) (a : ℕ) (wi : ℤ) (t : ℝ≥0)
    (sU witt_pullback X Y : ℕ → ℝ → ℝ≥0) (δ₀ : ℝ) : Prop :=
  sc.ω.hol_101 (1 / 8) (fun P =>
    ∀ E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (exi_114 E₁ E₂) →
      (Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P)) → ((a : ℕ) : prime_field_alg_closure P) ≠ 0 →
      (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : prime_field_alg_closure P) ≠ 0) →
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
        (∀ v, z (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
          t • (w.con_100 P sc.n sU (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
            w.con_100 P sc.n witt_pullback E₂)) →
        dist (((k : ℝ≥0) * t)⁻¹ • finite_point_modification (P : ℕ)
            (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z
            ((((wi : ℤ) : prime_field_alg_closure P) + ((a : ℕ) : prime_field_alg_closure P)⁻¹ : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
          (w.con_100 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
              (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.con_100 P sc.n Y E₂) ≤ δ₀)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets
