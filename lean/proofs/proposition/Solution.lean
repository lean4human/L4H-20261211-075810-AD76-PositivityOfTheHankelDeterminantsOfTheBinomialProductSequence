import Target

open intervalIntegral MeasureTheory Set

/- The parametrisation.

`q v = (1 - v)^3 + v^3`, `g v = v^3 / q v` (strictly increasing, `g 0 = 0`, `g 1 = 1`),
`w1 v = (1 - v) / q v`, `w2 v = v / q v`.
With `M w n = ∫₀¹ g^n w`, one has
`M w1 (n+1) / M w1 n = (3n+1)/(3n+3)` and `M w2 (n+1) / M w2 n = (3n+2)/(3n+3)`,
so `c_n = (3n)!/(n!)^3 = 27^n M w1 n M w2 n / (M w1 0 M w2 0)`.
(This is the Penson–Solomon representation `X = 27 U V` with beta variables,
after the substitution `u = v^3/((1-v)^3+v^3)`.) -/

noncomputable def qq (v : ℝ) : ℝ := 1 - 3 * v + 3 * v ^ 2

lemma qq_pos (v : ℝ) : 0 < qq v := by
  unfold qq; nlinarith [sq_nonneg (2 * v - 1)]

lemma qq_ne (v : ℝ) : qq v ≠ 0 := (qq_pos v).ne'

@[fun_prop] lemma continuous_qq : Continuous qq := by
  unfold qq; fun_prop

lemma hasDerivAt_qq (x : ℝ) : HasDerivAt qq (6 * x - 3) x := by
  have h := (((hasDerivAt_id x).const_mul (3:ℝ)).const_sub (1:ℝ)).add
    ((hasDerivAt_pow 2 x).const_mul (3:ℝ))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [qq]
  · norm_num <;> ring

lemma hasDerivAt_qinv (x : ℝ) :
    HasDerivAt (fun v => (qq v)⁻¹) (-(6 * x - 3) * (qq x)⁻¹ ^ 2) x := by
  have h := (hasDerivAt_qq x).inv (qq_ne x)
  rw [div_eq_mul_inv, ← inv_pow] at h
  exact h

noncomputable def gg (v : ℝ) : ℝ := v ^ 3 / qq v
noncomputable def w1 (v : ℝ) : ℝ := (1 - v) / qq v
noncomputable def w2 (v : ℝ) : ℝ := v / qq v

@[fun_prop] lemma continuous_gg : Continuous gg :=
  (continuous_pow 3).div continuous_qq qq_ne
@[fun_prop] lemma continuous_w1 : Continuous w1 :=
  (continuous_const.sub continuous_id).div continuous_qq qq_ne
@[fun_prop] lemma continuous_w2 : Continuous w2 :=
  continuous_id.div continuous_qq qq_ne

lemma gg_pos {v : ℝ} (hv : 0 < v) : 0 < gg v := by
  unfold gg; have := qq_pos v; positivity

lemma gg_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ gg v := by
  unfold gg; have := qq_pos v; positivity

lemma gg_injective : Function.Injective gg := by
  intro a b h
  unfold gg at h
  rw [div_eq_div_iff (qq_ne a) (qq_ne b)] at h
  have h2 : (a * (1 - b)) ^ 3 = (b * (1 - a)) ^ 3 := by
    unfold qq at h; linear_combination h
  have h3 : a * (1 - b) = b * (1 - a) := (Odd.pow_inj ⟨1, by norm_num⟩).mp h2
  linarith

lemma w1_nonneg : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ w1 v := fun v hv =>
  div_nonneg (by linarith [hv.2]) (qq_pos v).le
lemma w1_pos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < w1 v := fun v hv =>
  div_pos (by linarith [hv.2]) (qq_pos v)
lemma w2_nonneg : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ w2 v := fun v hv =>
  div_nonneg hv.1 (qq_pos v).le
lemma w2_pos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < w2 v := fun v hv =>
  div_pos hv.1 (qq_pos v)

-- Moments and positive definite Hankel forms.

noncomputable def Mw (w : ℝ → ℝ) (n : ℕ) : ℝ := ∫ v in (0:ℝ)..1, gg v ^ n * w v

noncomputable def HankelPD (a : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → ℝ), x ≠ 0 → 0 < ∑ i, ∑ j, x i * x j * a (i.val + j.val)

lemma wp_integral_double_sum {k : ℕ} (c : Fin k → Fin k → ℝ) (F : Fin k → Fin k → ℝ → ℝ)
    (hF : ∀ i j, Continuous (F i j)) :
    ∫ v in (0:ℝ)..1, ∑ i, ∑ j, c i j * F i j v
      = ∑ i, ∑ j, c i j * ∫ v in (0:ℝ)..1, F i j v := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      exact intervalIntegral.integral_const_mul _ _
    · intro j _
      exact (continuous_const.mul (hF i j)).intervalIntegrable 0 1
  · intro i _
    exact (continuous_finset_sum _
      (fun j _ => continuous_const.mul (hF i j))).intervalIntegrable 0 1

/-- Base case: the Hankel forms of a moment sequence with infinite support. -/
lemma hankelPD_Mw (w : ℝ → ℝ) (hw : Continuous w) (hnn : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ w v)
    (hpos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < w v) : HankelPD (Mw w) := by
  classical
  intro k y hy
  have hpt : ∀ v, (∑ i : Fin k, y i * gg v ^ i.val) ^ 2 * w v
      = ∑ i : Fin k, ∑ j : Fin k, (y i * y j) * (gg v ^ (i.val + j.val) * w v) := by
    intro v
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add]; ring
  have key : ∑ i : Fin k, ∑ j : Fin k, y i * y j * Mw w (i.val + j.val)
      = ∫ v in (0:ℝ)..1, (∑ i : Fin k, y i * gg v ^ i.val) ^ 2 * w v := by
    simp_rw [hpt]
    rw [wp_integral_double_sum (fun i j => y i * y j) (fun i j v => gg v ^ (i.val + j.val) * w v)
      (fun i j => (by fun_prop : Continuous fun v => gg v ^ (i.val + j.val) * w v))]
    rfl
  rw [key]
  obtain ⟨p, hp_def⟩ : ∃ p : Polynomial ℝ,
      p = ∑ i : Fin k, Polynomial.C (y i) * Polynomial.X ^ (i.val) := ⟨_, rfl⟩
  have hpeval : ∀ z, p.eval z = ∑ i : Fin k, y i * z ^ i.val := by
    intro z; simp [hp_def, Polynomial.eval_finset_sum]
  have hp : p ≠ 0 := by
    intro h0
    apply hy
    funext i
    have := congrArg (fun q => Polynomial.coeff q i.val) h0
    simp only [hp_def, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    simpa [Fin.val_inj] using this
  have hfin : (gg ⁻¹' {z | p.IsRoot z}).Finite :=
    Set.Finite.preimage (fun a _ b _ hab => gg_injective hab)
      (Polynomial.finite_setOfPred_isRoot hp)
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.uIoc (0:ℝ) 1)]
      fun v => (∑ i : Fin k, y i * gg v ^ i.val) ^ 2 * w v := by
    rw [Set.uIoc_of_le zero_le_one]
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun v hv => ?_)
    exact mul_nonneg (sq_nonneg _) (hnn v (Ioc_subset_Icc_self hv))
  have hint : IntervalIntegrable
      (fun v => (∑ i : Fin k, y i * gg v ^ i.val) ^ 2 * w v) volume 0 1 :=
    (((continuous_finset_sum _ fun i _ =>
      (by fun_prop : Continuous fun v => y i * gg v ^ i.val)).pow 2).mul hw).intervalIntegrable 0 1
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn' hint]
  refine ⟨zero_lt_one, ?_⟩
  have hsub : Ioo (0:ℝ) 1 \ (gg ⁻¹' {z | p.IsRoot z}) ⊆
      Function.support (fun v => (∑ i : Fin k, y i * gg v ^ i.val) ^ 2 * w v) ∩ Ioc 0 1 := by
    intro v hv
    refine ⟨?_, Ioo_subset_Ioc_self hv.1⟩
    rw [Function.mem_support]
    apply mul_ne_zero
    · apply pow_ne_zero
      intro h0
      apply hv.2
      show p.IsRoot (gg v)
      rw [Polynomial.IsRoot.def, hpeval]
      exact h0
    · exact (hpos v hv.1).ne'
  have hvol : (0 : ENNReal) < volume (Ioo (0:ℝ) 1) := by simp
  calc (0 : ENNReal) < volume (Ioo (0:ℝ) 1) := hvol
    _ = volume (Ioo (0:ℝ) 1 \ (gg ⁻¹' {z | p.IsRoot z})) :=
        (measure_sdiff_null (hfin.measure_zero _)).symm
    _ ≤ _ := measure_mono hsub

/-- Multiplying by a further moment sequence (Schur product, by integration). -/
lemma hankelPD_mul (a : ℕ → ℝ) (ha : HankelPD a) (w : ℝ → ℝ) (hw : Continuous w)
    (hpos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < w v) : HankelPD (fun n => a n * Mw w n) := by
  intro k x hx
  dsimp only
  have hpt : ∀ v, (∑ i : Fin k, ∑ j : Fin k,
        (x i * gg v ^ i.val) * (x j * gg v ^ j.val) * a (i.val + j.val)) * w v
      = ∑ i : Fin k, ∑ j : Fin k,
        (x i * x j * a (i.val + j.val)) * (gg v ^ (i.val + j.val) * w v) := by
    intro v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add]; ring
  have key : ∑ i : Fin k, ∑ j : Fin k, x i * x j * (a (i.val + j.val) * Mw w (i.val + j.val))
      = ∫ v in (0:ℝ)..1, (∑ i : Fin k, ∑ j : Fin k,
          (x i * gg v ^ i.val) * (x j * gg v ^ j.val) * a (i.val + j.val)) * w v := by
    simp_rw [hpt]
    rw [wp_integral_double_sum (fun i j => x i * x j * a (i.val + j.val))
      (fun i j v => gg v ^ (i.val + j.val) * w v)
      (fun i j => (by fun_prop : Continuous fun v => gg v ^ (i.val + j.val) * w v))]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [Mw]; ring
  rw [key]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact ((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (by fun_prop : Continuous fun v =>
        (x i * gg v ^ i.val) * (x j * gg v ^ j.val) * a (i.val + j.val))).mul
      hw).intervalIntegrable 0 1
  · intro v hv
    apply mul_pos _ (hpos v hv)
    apply ha k (fun i => x i * gg v ^ i.val)
    intro h0
    apply hx
    funext i
    have h1 := congrFun h0 i
    simp only [Pi.zero_apply] at h1 ⊢
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (gg_pos hv.1).ne')
  · norm_num

lemma hankelPD_scale (a : ℕ → ℝ) (ha : HankelPD a) (K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    HankelPD (fun n => K * L ^ n * a n) := by
  intro k x hx
  dsimp only
  have hy : (fun i : Fin k => x i * L ^ i.val) ≠ 0 := by
    intro h0; apply hx; funext i
    have h1 := congrFun h0 i
    simp only [Pi.zero_apply] at h1 ⊢
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ hL.ne')
  have e : ∑ i : Fin k, ∑ j : Fin k, x i * x j * (K * L ^ (i.val + j.val) * a (i.val + j.val))
      = K * ∑ i : Fin k, ∑ j : Fin k,
          (x i * L ^ i.val) * (x j * L ^ j.val) * a (i.val + j.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add]; ring
  rw [e]
  exact mul_pos hK (ha k _ hy)

lemma det_pos_of_hankelPD (a : ℕ → ℝ) (ha : HankelPD a) (k : ℕ) :
    0 < (Matrix.of fun i j : Fin k => a (i.val + j.val)).det := by
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [add_comm]
  · intro x hx
    have h := ha k x hx
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

lemma Mw_pos (w : ℝ → ℝ) (hw : Continuous w) (hpos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < w v) (n : ℕ) :
    0 < Mw w n := by
  unfold Mw
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by fun_prop : Continuous fun v => gg v ^ n * w v).intervalIntegrable 0 1
  · intro v hv; exact mul_pos (pow_pos (gg_pos hv.1) n) (hpos v hv)
  · norm_num

lemma Mw_succ (w : ℝ → ℝ) (n : ℕ) : Mw w (n + 1) = Mw (fun v => gg v * w v) n := by
  unfold Mw
  congr 1
  funext v
  ring

-- The moment recursions, by the fundamental theorem of calculus.

noncomputable def F1 (n : ℕ) (v : ℝ) : ℝ := v ^ (3 * n + 1) * (1 - v) ^ 2 * (qq v)⁻¹ ^ (n + 1)
noncomputable def F2 (n : ℕ) (v : ℝ) : ℝ := v ^ (3 * n + 2) * (1 - v) * (qq v)⁻¹ ^ (n + 1)

lemma hasDerivAt_F1 (n : ℕ) (x : ℝ) :
    HasDerivAt (F1 n)
      ((3 * (n:ℝ) + 1) * (gg x ^ n * w1 x) - (3 * n + 3) * (gg x ^ (n + 1) * w1 x)) x := by
  have h := ((hasDerivAt_pow (3 * n + 1) x).mul
    (((hasDerivAt_id x).const_sub (1:ℝ)).pow 2)).mul ((hasDerivAt_qinv x).pow (n + 1))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [F1]
  · have hR : (qq x)⁻¹ * (1 - 3 * x + 3 * x ^ 2) = 1 := inv_mul_cancel₀ (qq_ne x)
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, id, gg, w1, div_eq_mul_inv,
      show 3 * n + 1 - 1 = 3 * n by omega, show n + 1 - 1 = n by omega,
      show (2:ℕ) - 1 = 1 by norm_num]
    push_cast
    linear_combination (3 * (n:ℝ) + 3) * x ^ (3 * n + 1) * (1 - x) * (qq x)⁻¹ ^ (n + 1) * hR

lemma hasDerivAt_F2 (n : ℕ) (x : ℝ) :
    HasDerivAt (F2 n)
      ((3 * (n:ℝ) + 2) * (gg x ^ n * w2 x) - (3 * n + 3) * (gg x ^ (n + 1) * w2 x)) x := by
  have h := ((hasDerivAt_pow (3 * n + 2) x).mul
    ((hasDerivAt_id x).const_sub (1:ℝ))).mul ((hasDerivAt_qinv x).pow (n + 1))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [F2]
  · have hR : (qq x)⁻¹ * (1 - 3 * x + 3 * x ^ 2) = 1 := inv_mul_cancel₀ (qq_ne x)
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, id, gg, w2, div_eq_mul_inv,
      show 3 * n + 2 - 1 = 3 * n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast
    linear_combination (3 * (n:ℝ) + 3) * x ^ (3 * n + 2) * (qq x)⁻¹ ^ (n + 1) * hR

lemma rec1 (n : ℕ) : (3 * (n:ℝ) + 3) * Mw w1 (n + 1) = (3 * n + 1) * Mw w1 n := by
  have hint1 : IntervalIntegrable (fun x => gg x ^ n * w1 x) volume 0 1 :=
    (by fun_prop : Continuous fun x => gg x ^ n * w1 x).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x => gg x ^ (n + 1) * w1 x) volume 0 1 :=
    (by fun_prop : Continuous fun x => gg x ^ (n + 1) * w1 x).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F1 n)
    (f' := fun x => (3 * (n:ℝ) + 1) * (gg x ^ n * w1 x) - (3 * n + 3) * (gg x ^ (n + 1) * w1 x))
    (fun x _ => hasDerivAt_F1 n x) ((hint1.const_mul _).sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have h0 : F1 n 0 = 0 := by simp [F1]
  have h1 : F1 n 1 = 0 := by simp [F1]
  rw [h0, h1] at h
  unfold Mw
  linarith

lemma rec2 (n : ℕ) : (3 * (n:ℝ) + 3) * Mw w2 (n + 1) = (3 * n + 2) * Mw w2 n := by
  have hint1 : IntervalIntegrable (fun x => gg x ^ n * w2 x) volume 0 1 :=
    (by fun_prop : Continuous fun x => gg x ^ n * w2 x).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x => gg x ^ (n + 1) * w2 x) volume 0 1 :=
    (by fun_prop : Continuous fun x => gg x ^ (n + 1) * w2 x).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F2 n)
    (f' := fun x => (3 * (n:ℝ) + 2) * (gg x ^ n * w2 x) - (3 * n + 3) * (gg x ^ (n + 1) * w2 x))
    (fun x _ => hasDerivAt_F2 n x) ((hint1.const_mul _).sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have h0 : F2 n 0 = 0 := by simp [F2]
  have h1 : F2 n 1 = 0 := by simp [F2]
  rw [h0, h1] at h
  unfold Mw
  linarith

-- The sequence c_n = C(2n,n) C(3n,n).

lemma sunC_real (n : ℕ) : (sunC n : ℝ) = ((2 * n).choose n : ℝ) * ((3 * n).choose n : ℝ) := by
  unfold sunC; push_cast; ring

lemma sunC_rec (n : ℕ) :
    ((n:ℝ) + 1) ^ 2 * (sunC (n + 1) : ℝ) = 3 * (3 * n + 1) * (3 * n + 2) * (sunC n : ℝ) := by
  rw [sunC_real, sunC_real, show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
  have a1 := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom_eq_two_mul_choose] at a1
  have b1 : (3 * n + 2 + 1) * (3 * n + 2).choose n = (3 * n + 2 + 1).choose (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (3 * n + 2) n
  have b2 : (3 * n + 1).choose n * (3 * n + 2) = (3 * n + 2).choose n * (2 * n + 2) := by
    have := Nat.choose_mul_succ_eq (3 * n + 1) n
    rw [show 3 * n + 1 + 1 - n = 2 * n + 2 by omega] at this
    exact this
  have b3 : (3 * n).choose n * (3 * n + 1) = (3 * n + 1).choose n * (2 * n + 1) := by
    have := Nat.choose_mul_succ_eq (3 * n) n
    rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at this
    exact this
  have a1R : ((n:ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)
      = 2 * (2 * n + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast a1
  have b1R : (3 * (n:ℝ) + 2 + 1) * ((3 * n + 2).choose n : ℝ)
      = ((3 * n + 2 + 1).choose (n + 1) : ℝ) * ((n:ℝ) + 1) := by exact_mod_cast b1
  have b2R : ((3 * n + 1).choose n : ℝ) * (3 * (n:ℝ) + 2)
      = ((3 * n + 2).choose n : ℝ) * (2 * (n:ℝ) + 2) := by exact_mod_cast b2
  have b3R : ((3 * n).choose n : ℝ) * (3 * (n:ℝ) + 1)
      = ((3 * n + 1).choose n : ℝ) * (2 * (n:ℝ) + 1) := by exact_mod_cast b3
  set C2' := ((2 * (n + 1)).choose (n + 1) : ℝ)
  set C2 := ((2 * n).choose n : ℝ)
  set B' := ((3 * n + 2 + 1).choose (n + 1) : ℝ)
  set B2 := ((3 * n + 2).choose n : ℝ)
  set B1 := ((3 * n + 1).choose n : ℝ)
  set B := ((3 * n).choose n : ℝ)
  have hm : (2 * (n:ℝ) + 2) * (2 * n + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  linear_combination (2 * (n:ℝ) + 2) * (2 * n + 1) * (n + 1) * B' * a1R
    - 2 * (2 * (n:ℝ) + 1) ^ 2 * (2 * n + 2) * C2 * b1R
    - 2 * (2 * (n:ℝ) + 1) ^ 2 * (3 * n + 3) * C2 * b2R
    - 2 * (2 * (n:ℝ) + 1) * (3 * n + 3) * (3 * n + 2) * C2 * b3R

noncomputable def K0 : ℝ := Mw w1 0 * Mw w2 0

lemma K0_pos : 0 < K0 :=
  mul_pos (Mw_pos w1 continuous_w1 w1_pos 0) (Mw_pos w2 continuous_w2 w2_pos 0)

lemma sunC_eq (n : ℕ) : (sunC n : ℝ) * K0 = 27 ^ n * (Mw w1 n * Mw w2 n) := by
  induction n with
  | zero => simp [sunC, K0]
  | succ n ih =>
    have e1 := rec1 n
    have e2 := rec2 n
    have e0 := sunC_rec n
    have hm : (9:ℝ) * ((n:ℝ) + 1) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hm
    linear_combination 9 * K0 * e0 + 27 * (3 * (n:ℝ) + 1) * (3 * n + 2) * ih
      - 27 ^ (n + 1) * (3 * (n:ℝ) + 3) * Mw w2 (n + 1) * e1
      - 27 ^ (n + 1) * (3 * (n:ℝ) + 1) * Mw w1 n * e2

lemma sunC_eq' (n : ℕ) : (sunC n : ℝ) = K0⁻¹ * 27 ^ n * (Mw w1 n * Mw w2 n) := by
  rw [mul_assoc, ← sunC_eq n]
  field_simp [K0_pos.ne']

lemma hankel_D : HankelPD (fun n => (sunC n : ℝ)) := by
  have hA := hankelPD_mul (Mw w1) (hankelPD_Mw w1 continuous_w1 w1_nonneg w1_pos)
    w2 continuous_w2 w2_pos
  have hS := hankelPD_scale _ hA K0⁻¹ 27 (inv_pos.mpr K0_pos) (by norm_num)
  have e : (fun n => (sunC n : ℝ)) = fun n => K0⁻¹ * 27 ^ n * (Mw w1 n * Mw w2 n) := by
    funext n; exact sunC_eq' n
  rw [e]; exact hS

lemma hankel_E : HankelPD (fun n => (sunC (n + 1) : ℝ)) := by
  have hc1 : Continuous fun v => gg v * w1 v := by fun_prop
  have hc2 : Continuous fun v => gg v * w2 v := by fun_prop
  have hn1 : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ gg v * w1 v := fun v hv =>
    mul_nonneg (gg_nonneg hv.1) (w1_nonneg v hv)
  have hp1 : ∀ v ∈ Ioo (0:ℝ) 1, 0 < gg v * w1 v := fun v hv =>
    mul_pos (gg_pos hv.1) (w1_pos v hv)
  have hp2 : ∀ v ∈ Ioo (0:ℝ) 1, 0 < gg v * w2 v := fun v hv =>
    mul_pos (gg_pos hv.1) (w2_pos v hv)
  have hA := hankelPD_mul (Mw fun v => gg v * w1 v) (hankelPD_Mw _ hc1 hn1 hp1) _ hc2 hp2
  have hS := hankelPD_scale _ hA (K0⁻¹ * 27) 27
    (mul_pos (inv_pos.mpr K0_pos) (by norm_num)) (by norm_num)
  have e : (fun n => (sunC (n + 1) : ℝ)) = fun n => (K0⁻¹ * 27) * 27 ^ n *
      (Mw (fun v => gg v * w1 v) n * Mw (fun v => gg v * w2 v) n) := by
    funext n
    rw [sunC_eq', Mw_succ, Mw_succ, pow_succ]
    ring
  rw [e]; exact hS

lemma wp_cast_det {k : ℕ} (M : Fin k → Fin k → ℤ) :
    (((Matrix.of M).det : ℤ) : ℝ) = (Matrix.of fun i j => (M i j : ℝ)).det := by
  rw [show (((Matrix.of M).det : ℤ) : ℝ) = (Int.castRingHom ℝ) (Matrix.of M).det from rfl,
    RingHom.map_det]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  refine ⟨?_, ?_⟩
  · have h := det_pos_of_hankelPD _ hankel_D k
    have : (0:ℝ) < (sunD k : ℝ) := by
      rw [sunD, wp_cast_det]
      exact h
    exact_mod_cast this
  · have h := det_pos_of_hankelPD _ hankel_E k
    have : (0:ℝ) < (sunE k : ℝ) := by
      rw [sunE, wp_cast_det]
      exact h
    exact_mod_cast this
