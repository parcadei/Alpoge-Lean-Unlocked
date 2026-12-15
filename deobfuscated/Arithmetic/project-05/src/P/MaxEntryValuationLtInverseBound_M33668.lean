module
public import P.AlgOfSizeMono_M54750
public import P.WittSpecializationOfSurjective_M52021
public import P.ExceptionalSingleton_M20375
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace lifted_polynomial_growth
open MvPolynomial w_arith.V.EffectiveForm_1

def max_101 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem scale_bounds_of_finite_scale {G G' : ℕ → ℕ} (h : theta_locus_at 1 G G') (g : ℕ) :
    (max_101 G g + 1) ^ g ≤ G' g ∧ G (max_101 G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_arg_3746, h_loc_102, -⟩ := polynomial_presentation_property G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (h_arg_3746 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (h_arg_3746 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (h_arg_3746 3 g _ _ (up h0 (by omega)) a2).1
  have le_one_sub_inv_mul : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (h_arg_3746 4 g _ _ a3 (up h1 (by omega))).1
  have iterate_two_pow_le_ack : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl le_one_sub_inv_mul
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have evr_100 : g + g ≤ G^[1] g := (h_arg_3746 0 g g g h0 h0).1
  have blm_100 : G (g + g) ≤ G^[2] g := (h_arg_3746 1 g (g + g) (g + g) evr_100 evr_100).2.2.2.2.2
  have c1 : max_101 G g ≤ G^[28] g := by
    have s1 := (h_arg_3746 25 g _ _ iterate_two_pow_le_ack (up blm_100 (by omega))).1
    have s2 := (h_arg_3746 26 g _ _ s1 (up h0 (by omega))).1
    exact (h_arg_3746 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : max_101 G g + 1 ≤ G^[29] g := (h_arg_3746 28 g _ _ c1 (up h1 (by omega))).1
  have curve_point_vanishing_of_fiber_hypotheses : (max_101 G g + 1) ^ g ≤ G^[30] g := (h_arg_3746 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have integer_ring_criterion_of_saturation : G (max_101 G g) ≤ G^[29] g := (h_arg_3746 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have h_le_6153 : 30 ≤ G^[99] g := le_trans (by norm_num) ((h_loc_102 g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have h_le_5412 := h.2 g
    simp only [Function.iterate_one, jump_1] at h_le_5412
    exact (hmono 30 (G^[99] g) g g h_le_6153 le_rfl).trans h_le_5412
  exact ⟨curve_point_vanishing_of_fiber_hypotheses.trans hj, integer_ring_criterion_of_saturation.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem exists_small_nat_eval_ne_zero {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! szp_100
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact szp_100 c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem mv_polynomial_total_degree_map_le {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem eval_int_cast_map {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem scalar_tower_coordinate_bound (S : SmoothHomogeneousPresentation) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {h_loc_18639 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.projective_chart_condition_1 h_loc_18639 ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : is_specialization_over S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.FieldValuedPoint S.E, s.BaseChangeCompatibility w ∧ w h_loc_18639 = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w h_loc_18639 = 1 := by
    have := h (X (Sum.inr h_loc_18639) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hρ ⟨h_loc_18639, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end lifted_polynomial_growth

open lifted_polynomial_growth MvPolynomial w_arith.V.EffectiveForm_1

theorem lifted_polynomial_growth_1 : lifted_polynomial_growth := by
  intro G G' blo_104 hT h_loc_7162 S g θ hS K₀ _ _ _ _ Z h_loc_18639 ζ T₀ int_109 hloc q hq h_arg_355
  classical
  obtain ⟨h_loc_18873, h_loc_3697, hind, hsize⟩ := int_109
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨h_inj_21, h_mem_1736, hsz'⟩ := algebraic_independent_of_bounded_coordinates S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, h_le_2157, h_arg_8134⟩ := h_loc_7162 (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) h_inj_21 h_mem_1736
    (fun l => exceptional_mono_1 (hsz' l) (by omega))
  set D := max_101 G g with h_arg_1973
  have h_mem_12 : g + g ≤ D := by simp only [h_arg_1973, max_101]; omega
  have h_loc_9608 : G (g + g) ≤ D := by simp only [h_arg_1973, max_101]; omega
  set adjoint_intertwining_eq : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with h_mem_2379
  have h_ne_zero_314 : adjoint_intertwining_eq ≠ 0 := by
    rw [h_mem_2379, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have h_le_1412 : adjoint_intertwining_eq.totalDegree ≤ D := ((mv_polynomial_total_degree_map_le _ _).trans h_le_2157).trans h_loc_9608
  have h_loc_8381 : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) adjoint_intertwining_eq = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [h_mem_2379]
    exact eval_int_cast_map c a
  obtain ⟨c₀, h_arg_4569, hc₀⟩ := exists_small_nat_eval_ne_zero h_ne_zero_314 h_le_1412
  have h_loc_17017 : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [h_loc_8381, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨h_arg_4569, h_loc_17017⟩
  choose w h_loc_17994 h_loc_19083 using fun c => h_arg_8134 D (cc c) h_mem_12 (hcc c).1 (hcc c).2
  choose s hs hw1 h_mem_1890 using fun c => scalar_tower_coordinate_bound S (Ω := Ω) h_loc_18873 (h_loc_19083 c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    exceptional_mono_1 (exceptional_singleton (h_loc_17994 (e j) l)) (scale_bounds_of_finite_scale blo_104 g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (scale_bounds_of_finite_scale blo_104 g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, h_arg_12098, h_arg_8491⟩ := field_point_coordinate_bound S hS h_loc_18873 h_loc_3697 hloc hq h_arg_355 X
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_arg_3327⟩ := independent_family_degree_bound blo_104.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg h_arg_12098
  have h_loc_9541 : (H * adjoint_intertwining_eq).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : adjoint_intertwining_eq.totalDegree ≤ G (g + g) := (mv_polynomial_total_degree_map_le (Int.castRingHom S.E) a).trans h_le_2157
    have h_loc_18705 : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, h_ne_zero_817, hc⟩ := exists_small_nat_eval_ne_zero (mul_ne_zero h_ne_zero_173 h_ne_zero_314) h_loc_9541
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [h_loc_8381, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (h_ne_zero_817 i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (h_ne_zero_817 i)⟩ with hc'
  have h_loc_15872 : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have h_mem_195 : (S.arithmeticAction_1 τ (s c')).BaseChangeCompatibility fun l => τ (w c' l) := S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' h_loc_18639) = 1 := by rw [hw1, map_one]
  have commuting_matrix_polynomial_relation : Z.Specialises_1 S.E (S.arithmeticAction_1 τ (s c')) := by
    have : S.arithmeticAction_1 τ (s c') ∈ S.binary_witt_polynomials Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : is_specialization_over S.E ζ fun l => τ (w c' l) := (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_3697 h_mem_195 h_loc_18873.2.1 hτ1).1 commuting_matrix_polynomial_relation
  have h_loc_22121 : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [h_mem_1890, h_loc_15872, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact h_arg_8491 _ _ h_mem_195 hτ1 (h_arg_3327 S.E _ hspec h_loc_22121)

end Corollaries_1.LogCotangent_1
