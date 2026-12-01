import RangeInputs

open Real
noncomputable section
namespace Research.CatalanRange
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
private def b0 : Box := ⟨200,200,70710678118,70710678119,76512284937,76512298876,490⟩
private theorem cert0 : certified b0 := by decide +kernel
private def b1 : Box := ⟨201,201,70534561585,70534561586,76578517755,76578531694,490⟩
private theorem cert1 : certified b1 := by decide +kernel
private def b2 : Box := ⟨202,202,70359754473,70359754474,76644094326,76644108265,491⟩
private theorem cert2 : certified b2 := by decide +kernel
private def b3 : Box := ⟨203,203,70186240634,70186240635,76709024357,76709038296,491⟩
private theorem cert3 : certified b3 := by decide +kernel
private def b4 : Box := ⟨204,204,70014004201,70014004202,76773317362,76773331301,492⟩
private theorem cert4 : certified b4 := by decide +kernel
private def b5 : Box := ⟨205,205,69843029576,69843029577,76836982670,76836996610,492⟩
private theorem cert5 : certified b5 := by decide +kernel
private def b6 : Box := ⟨206,206,69673301429,69673301430,76900029429,76900043368,492⟩
private theorem cert6 : certified b6 := by decide +kernel
private def b7 : Box := ⟨207,207,69504804685,69504804686,76962466609,76962480549,493⟩
private theorem cert7 : certified b7 := by decide +kernel
private def b8 : Box := ⟨208,208,69337524528,69337524529,77024303010,77024316950,493⟩
private theorem cert8 : certified b8 := by decide +kernel
private def b9 : Box := ⟨209,209,69171446386,69171446387,77085547260,77085561200,494⟩
private theorem cert9 : certified b9 := by decide +kernel
private def b10 : Box := ⟨210,210,69006555934,69006555935,77146207824,77146221765,494⟩
private theorem cert10 : certified b10 := by decide +kernel
private def b11 : Box := ⟨211,211,68842839082,68842839083,77206293009,77206306949,495⟩
private theorem cert11 : certified b11 := by decide +kernel
private def b12 : Box := ⟨212,213,68518870982,68680281975,77265787830,77324806744,496⟩
private theorem cert12 : certified b12 := by decide +kernel
private def b13 : Box := ⟨214,215,68199433947,68358592703,77383154504,77441077049,496⟩
private theorem cert13 : certified b13 := by decide +kernel
private def b14 : Box := ⟨216,217,67884423330,68041381744,77498346238,77555202689,497⟩
private theorem cert14 : certified b14 := by decide +kernel
private def b15 : Box := ⟨218,219,67573737839,67728546148,77611422930,77667242460,498⟩
private theorem cert15 : certified b15 := by decide +kernel
private def b16 : Box := ⟨220,221,67267279399,67419986247,77722442304,77777253029,499⟩
private theorem cert16 : certified b16 := by decide +kernel
private def b17 : Box := ⟨222,223,66964953018,67115605522,77831460000,77885289029,500⟩
private theorem cert17 : certified b17 := by decide +kernel
private def b18 : Box := ⟨224,225,66666666666,66815310479,77938529670,77991403149,501⟩
private theorem cert18 : certified b18 := by decide +kernel
private def b19 : Box := ⟨226,227,66372331159,66519010524,78043703065,78095646221,501⟩
private theorem cert19 : certified b19 := by decide +kernel
private def b20 : Box := ⟨228,229,66081860045,66226617854,78147030119,78198067298,502⟩
private theorem cert20 : certified b20 := by decide +kernel
private def b21 : Box := ⟨230,231,65795169495,65938047340,78248559028,78298713734,503⟩
private theorem cert21 : certified b21 := by decide +kernel
private def b22 : Box := ⟨232,235,65232807305,65653216430,78348301686,78494899126,505⟩
private theorem cert22 : certified b22 := by decide +kernel
private def b23 : Box := ⟨236,239,64684622735,65094455491,78542781411,78684477990,506⟩
private theorem cert23 : certified b23 := by decide +kernel
private def b24 : Box := ⟨240,243,64150029909,64549722437,78730774443,78867811901,508⟩
private theorem cert24 : certified b24 := by decide +kernel
private def b25 : Box := ⟨244,247,63628476297,64018439967,78912599995,79045204430,509⟩
private theorem cert25 : certified b25 := by decide +kernel
private def b26 : Box := ⟨248,251,63119440309,63500063501,79088556676,79216939789,511⟩
private theorem cert26 : certified b26 := by decide +kernel
private def b27 : Box := ⟨252,255,62622429108,62994078835,79258924123,79383284346,512⟩
private theorem cert27 : certified b27 := by decide +kernel
private def b28 : Box := ⟨256,263,61662641597,62500000001,79423914560,79700837144,515⟩
private theorem cert28 : certified b28 := by decide +kernel
private def b29 : Box := ⟨264,271,60745673923,61545745490,79738987463,79999578362,518⟩
private theorem cert29 : certified b29 := by decide +kernel
private def b30 : Box := ⟨272,279,59868434008,60633906260,80035516280,80281178916,520⟩
private theorem cert30 : certified b30 := by decide +kernel
private def b31 : Box := ⟨280,287,59028133610,59761430467,80315091379,80547072853,523⟩
private theorem cert31 : certified b31 := by decide +kernel
private def b32 : Box := ⟨288,295,58222250973,58925565099,80579126326,80798538597,526⟩
private theorem cert32 : certified b32 := by decide +kernel
private def b33 : Box := ⟨296,311,56704797712,58123819372,80828820433,81262706940,530⟩
private theorem cert33 : certified b33 := by decide +kernel
private def b34 : Box := ⟨312,327,55300126360,56613851708,81289897435,81681363802,535⟩
private theorem cert34 : certified b34 := by decide +kernel
private def b35 : Box := ⟨328,343,53994924715,55215763038,81705969825,82060947159,540⟩
private theorem cert35 : certified b35 := by decide +kernel
private def b36 : Box := ⟨344,359,52777981396,53916386602,82083320228,82406683193,544⟩
private theorem cert36 : certified b36 := by decide +kernel
private def b37 : Box := ⟨360,391,50572173742,52704627670,82427050638,83013310748,552⟩
private theorem cert37 : certified b37 := by decide +kernel
private def b38 : Box := ⟨392,423,48621663832,50507627228,83030423716,83528049791,559⟩
private theorem cert38 : certified b38 := by decide +kernel
private def b39 : Box := ⟨424,455,46880723093,48564293118,83542686814,83970366427,566⟩
private theorem cert39 : certified b39 := by decide +kernel
private def b40 : Box := ⟨456,519,43895128130,46829290580,83982972082,84691396214,578⟩
private theorem cert40 : certified b40 := by decide +kernel
private def b41 : Box := ⟨520,583,41415768328,43852900966,84701033745,85254012048,588⟩
private theorem cert41 : certified b41 := by decide +kernel
private def b42 : Box := ⟨584,711,37502930030,41380294431,85261621255,86075398323,607⟩
private theorem cert42 : certified b42 := by decide +kernel
private def b43 : Box := ⟨712,967,32157832069,37476584450,86080432587,87065688038,635⟩
private theorem cert43 : certified b43 := by decide +kernel
private def b44 : Box := ⟨968,1222,28606478384,32141217327,87068371087,87639518575,657⟩
private theorem cert44 : certified b44 := by decide +kernel
private def b45 : Box := ⟨1223,2244,21110016546,28594780786,87641187876,88630593805,713⟩
private theorem cert45 : certified b45 := by decide +kernel
private def b46 : Box := ⟨2245,4289,15269400167,21105314460,88631039627,89195525375,773⟩
private theorem cert46 : certified b46 := by decide +kernel
private def b47 : Box := ⟨4290,8379,10924558755,15267620414,89195635516,89498110145,835⟩
private theorem cert47 : certified b47 := by decide +kernel
private def b48 : Box := ⟨8380,16558,7771342700,10923906913,89498128431,89654846111,897⟩
private theorem cert48 : certified b48 := by decide +kernel
private def b49 : Box := ⟨16559,32917,5511754638,7771108041,89654840368,89734644813,961⟩
private theorem cert49 : certified b49 := by decide +kernel
private def b50 : Box := ⟨32918,65635,3903302908,5511670919,89734632923,89774907028,1025⟩
private theorem cert50 : certified b50 := by decide +kernel
private def b51 : Box := ⟨65636,131071,2762146400,3903273175,89774893585,89795129817,1088⟩
private theorem cert51 : certified b51 := by decide +kernel

/-- Uniform certified comparison on all 130872 integers in the middle range. -/
theorem middle_range {r : ℕ → ℝ} (rr : Rec r) {n : ℕ} (hn : 200≤n) (hi : n<131072) :
    gapExpr (n:ℝ) (r n)<17082/1000000 := by
  by_cases h0 : n≤200
  · exact certified_bound rr hn b0 ⟨(by change 200≤_; omega),h0⟩ cert0
  by_cases h1 : n≤201
  · exact certified_bound rr hn b1 ⟨(by change 201≤_; omega),h1⟩ cert1
  by_cases h2 : n≤202
  · exact certified_bound rr hn b2 ⟨(by change 202≤_; omega),h2⟩ cert2
  by_cases h3 : n≤203
  · exact certified_bound rr hn b3 ⟨(by change 203≤_; omega),h3⟩ cert3
  by_cases h4 : n≤204
  · exact certified_bound rr hn b4 ⟨(by change 204≤_; omega),h4⟩ cert4
  by_cases h5 : n≤205
  · exact certified_bound rr hn b5 ⟨(by change 205≤_; omega),h5⟩ cert5
  by_cases h6 : n≤206
  · exact certified_bound rr hn b6 ⟨(by change 206≤_; omega),h6⟩ cert6
  by_cases h7 : n≤207
  · exact certified_bound rr hn b7 ⟨(by change 207≤_; omega),h7⟩ cert7
  by_cases h8 : n≤208
  · exact certified_bound rr hn b8 ⟨(by change 208≤_; omega),h8⟩ cert8
  by_cases h9 : n≤209
  · exact certified_bound rr hn b9 ⟨(by change 209≤_; omega),h9⟩ cert9
  by_cases h10 : n≤210
  · exact certified_bound rr hn b10 ⟨(by change 210≤_; omega),h10⟩ cert10
  by_cases h11 : n≤211
  · exact certified_bound rr hn b11 ⟨(by change 211≤_; omega),h11⟩ cert11
  by_cases h12 : n≤213
  · exact certified_bound rr hn b12 ⟨(by change 212≤_; omega),h12⟩ cert12
  by_cases h13 : n≤215
  · exact certified_bound rr hn b13 ⟨(by change 214≤_; omega),h13⟩ cert13
  by_cases h14 : n≤217
  · exact certified_bound rr hn b14 ⟨(by change 216≤_; omega),h14⟩ cert14
  by_cases h15 : n≤219
  · exact certified_bound rr hn b15 ⟨(by change 218≤_; omega),h15⟩ cert15
  by_cases h16 : n≤221
  · exact certified_bound rr hn b16 ⟨(by change 220≤_; omega),h16⟩ cert16
  by_cases h17 : n≤223
  · exact certified_bound rr hn b17 ⟨(by change 222≤_; omega),h17⟩ cert17
  by_cases h18 : n≤225
  · exact certified_bound rr hn b18 ⟨(by change 224≤_; omega),h18⟩ cert18
  by_cases h19 : n≤227
  · exact certified_bound rr hn b19 ⟨(by change 226≤_; omega),h19⟩ cert19
  by_cases h20 : n≤229
  · exact certified_bound rr hn b20 ⟨(by change 228≤_; omega),h20⟩ cert20
  by_cases h21 : n≤231
  · exact certified_bound rr hn b21 ⟨(by change 230≤_; omega),h21⟩ cert21
  by_cases h22 : n≤235
  · exact certified_bound rr hn b22 ⟨(by change 232≤_; omega),h22⟩ cert22
  by_cases h23 : n≤239
  · exact certified_bound rr hn b23 ⟨(by change 236≤_; omega),h23⟩ cert23
  by_cases h24 : n≤243
  · exact certified_bound rr hn b24 ⟨(by change 240≤_; omega),h24⟩ cert24
  by_cases h25 : n≤247
  · exact certified_bound rr hn b25 ⟨(by change 244≤_; omega),h25⟩ cert25
  by_cases h26 : n≤251
  · exact certified_bound rr hn b26 ⟨(by change 248≤_; omega),h26⟩ cert26
  by_cases h27 : n≤255
  · exact certified_bound rr hn b27 ⟨(by change 252≤_; omega),h27⟩ cert27
  by_cases h28 : n≤263
  · exact certified_bound rr hn b28 ⟨(by change 256≤_; omega),h28⟩ cert28
  by_cases h29 : n≤271
  · exact certified_bound rr hn b29 ⟨(by change 264≤_; omega),h29⟩ cert29
  by_cases h30 : n≤279
  · exact certified_bound rr hn b30 ⟨(by change 272≤_; omega),h30⟩ cert30
  by_cases h31 : n≤287
  · exact certified_bound rr hn b31 ⟨(by change 280≤_; omega),h31⟩ cert31
  by_cases h32 : n≤295
  · exact certified_bound rr hn b32 ⟨(by change 288≤_; omega),h32⟩ cert32
  by_cases h33 : n≤311
  · exact certified_bound rr hn b33 ⟨(by change 296≤_; omega),h33⟩ cert33
  by_cases h34 : n≤327
  · exact certified_bound rr hn b34 ⟨(by change 312≤_; omega),h34⟩ cert34
  by_cases h35 : n≤343
  · exact certified_bound rr hn b35 ⟨(by change 328≤_; omega),h35⟩ cert35
  by_cases h36 : n≤359
  · exact certified_bound rr hn b36 ⟨(by change 344≤_; omega),h36⟩ cert36
  by_cases h37 : n≤391
  · exact certified_bound rr hn b37 ⟨(by change 360≤_; omega),h37⟩ cert37
  by_cases h38 : n≤423
  · exact certified_bound rr hn b38 ⟨(by change 392≤_; omega),h38⟩ cert38
  by_cases h39 : n≤455
  · exact certified_bound rr hn b39 ⟨(by change 424≤_; omega),h39⟩ cert39
  by_cases h40 : n≤519
  · exact certified_bound rr hn b40 ⟨(by change 456≤_; omega),h40⟩ cert40
  by_cases h41 : n≤583
  · exact certified_bound rr hn b41 ⟨(by change 520≤_; omega),h41⟩ cert41
  by_cases h42 : n≤711
  · exact certified_bound rr hn b42 ⟨(by change 584≤_; omega),h42⟩ cert42
  by_cases h43 : n≤967
  · exact certified_bound rr hn b43 ⟨(by change 712≤_; omega),h43⟩ cert43
  by_cases h44 : n≤1222
  · exact certified_bound rr hn b44 ⟨(by change 968≤_; omega),h44⟩ cert44
  by_cases h45 : n≤2244
  · exact certified_bound rr hn b45 ⟨(by change 1223≤_; omega),h45⟩ cert45
  by_cases h46 : n≤4289
  · exact certified_bound rr hn b46 ⟨(by change 2245≤_; omega),h46⟩ cert46
  by_cases h47 : n≤8379
  · exact certified_bound rr hn b47 ⟨(by change 4290≤_; omega),h47⟩ cert47
  by_cases h48 : n≤16558
  · exact certified_bound rr hn b48 ⟨(by change 8380≤_; omega),h48⟩ cert48
  by_cases h49 : n≤32917
  · exact certified_bound rr hn b49 ⟨(by change 16559≤_; omega),h49⟩ cert49
  by_cases h50 : n≤65635
  · exact certified_bound rr hn b50 ⟨(by change 32918≤_; omega),h50⟩ cert50
  exact certified_bound rr hn b51 ⟨(by change 65636≤_; omega),(by change _≤131071;omega)⟩ cert51

end Research.CatalanRange
