import RankKeys
import RankClassify
open Research.RankCompute Research.ExactRank
namespace Research.CatalanGap
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

theorem data_lookup {n:ℕ} (hn:n+2≤199) : chunks 15 0 (table (n+1))=(row (n+2)).1 := by
  by_cases hl : n<99
  · by_cases hl : n<49
    · by_cases hl : n<24
      · by_cases hl : n<12
        · by_cases hl : n<6
          · by_cases hl : n<3
            · by_cases hl : n<1
              · have h : n=0 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup2).trans stats2
              · by_cases hl : n<2
                · have h : n=1 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup3).trans stats3
                · have h : n=2 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup4).trans stats4
            · by_cases hl : n<4
              · have h : n=3 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup5).trans stats5
              · by_cases hl : n<5
                · have h : n=4 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup6).trans stats6
                · have h : n=5 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup7).trans stats7
          · by_cases hl : n<9
            · by_cases hl : n<7
              · have h : n=6 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup8).trans stats8
              · by_cases hl : n<8
                · have h : n=7 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup9).trans stats9
                · have h : n=8 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup10).trans stats10
            · by_cases hl : n<10
              · have h : n=9 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup11).trans stats11
              · by_cases hl : n<11
                · have h : n=10 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup12).trans stats12
                · have h : n=11 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup13).trans stats13
        · by_cases hl : n<18
          · by_cases hl : n<15
            · by_cases hl : n<13
              · have h : n=12 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup14).trans stats14
              · by_cases hl : n<14
                · have h : n=13 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup15).trans stats15
                · have h : n=14 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup16).trans stats16
            · by_cases hl : n<16
              · have h : n=15 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup17).trans stats17
              · by_cases hl : n<17
                · have h : n=16 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup18).trans stats18
                · have h : n=17 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup19).trans stats19
          · by_cases hl : n<21
            · by_cases hl : n<19
              · have h : n=18 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup20).trans stats20
              · by_cases hl : n<20
                · have h : n=19 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup21).trans stats21
                · have h : n=20 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup22).trans stats22
            · by_cases hl : n<22
              · have h : n=21 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup23).trans stats23
              · by_cases hl : n<23
                · have h : n=22 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup24).trans stats24
                · have h : n=23 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup25).trans stats25
      · by_cases hl : n<36
        · by_cases hl : n<30
          · by_cases hl : n<27
            · by_cases hl : n<25
              · have h : n=24 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup26).trans stats26
              · by_cases hl : n<26
                · have h : n=25 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup27).trans stats27
                · have h : n=26 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup28).trans stats28
            · by_cases hl : n<28
              · have h : n=27 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup29).trans stats29
              · by_cases hl : n<29
                · have h : n=28 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup30).trans stats30
                · have h : n=29 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup31).trans stats31
          · by_cases hl : n<33
            · by_cases hl : n<31
              · have h : n=30 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup32).trans stats32
              · by_cases hl : n<32
                · have h : n=31 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup33).trans stats33
                · have h : n=32 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup34).trans stats34
            · by_cases hl : n<34
              · have h : n=33 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup35).trans stats35
              · by_cases hl : n<35
                · have h : n=34 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup36).trans stats36
                · have h : n=35 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup37).trans stats37
        · by_cases hl : n<42
          · by_cases hl : n<39
            · by_cases hl : n<37
              · have h : n=36 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup38).trans stats38
              · by_cases hl : n<38
                · have h : n=37 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup39).trans stats39
                · have h : n=38 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup40).trans stats40
            · by_cases hl : n<40
              · have h : n=39 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup41).trans stats41
              · by_cases hl : n<41
                · have h : n=40 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup42).trans stats42
                · have h : n=41 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup43).trans stats43
          · by_cases hl : n<45
            · by_cases hl : n<43
              · have h : n=42 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup44).trans stats44
              · by_cases hl : n<44
                · have h : n=43 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup45).trans stats45
                · have h : n=44 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup46).trans stats46
            · by_cases hl : n<47
              · by_cases hl : n<46
                · have h : n=45 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup47).trans stats47
                · have h : n=46 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup48).trans stats48
              · by_cases hl : n<48
                · have h : n=47 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup49).trans stats49
                · have h : n=48 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup50).trans stats50
    · by_cases hl : n<74
      · by_cases hl : n<61
        · by_cases hl : n<55
          · by_cases hl : n<52
            · by_cases hl : n<50
              · have h : n=49 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup51).trans stats51
              · by_cases hl : n<51
                · have h : n=50 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup52).trans stats52
                · have h : n=51 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup53).trans stats53
            · by_cases hl : n<53
              · have h : n=52 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup54).trans stats54
              · by_cases hl : n<54
                · have h : n=53 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup55).trans stats55
                · have h : n=54 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup56).trans stats56
          · by_cases hl : n<58
            · by_cases hl : n<56
              · have h : n=55 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup57).trans stats57
              · by_cases hl : n<57
                · have h : n=56 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup58).trans stats58
                · have h : n=57 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup59).trans stats59
            · by_cases hl : n<59
              · have h : n=58 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup60).trans stats60
              · by_cases hl : n<60
                · have h : n=59 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup61).trans stats61
                · have h : n=60 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup62).trans stats62
        · by_cases hl : n<67
          · by_cases hl : n<64
            · by_cases hl : n<62
              · have h : n=61 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup63).trans stats63
              · by_cases hl : n<63
                · have h : n=62 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup64).trans stats64
                · have h : n=63 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup65).trans stats65
            · by_cases hl : n<65
              · have h : n=64 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup66).trans stats66
              · by_cases hl : n<66
                · have h : n=65 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup67).trans stats67
                · have h : n=66 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup68).trans stats68
          · by_cases hl : n<70
            · by_cases hl : n<68
              · have h : n=67 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup69).trans stats69
              · by_cases hl : n<69
                · have h : n=68 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup70).trans stats70
                · have h : n=69 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup71).trans stats71
            · by_cases hl : n<72
              · by_cases hl : n<71
                · have h : n=70 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup72).trans stats72
                · have h : n=71 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup73).trans stats73
              · by_cases hl : n<73
                · have h : n=72 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup74).trans stats74
                · have h : n=73 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup75).trans stats75
      · by_cases hl : n<86
        · by_cases hl : n<80
          · by_cases hl : n<77
            · by_cases hl : n<75
              · have h : n=74 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup76).trans stats76
              · by_cases hl : n<76
                · have h : n=75 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup77).trans stats77
                · have h : n=76 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup78).trans stats78
            · by_cases hl : n<78
              · have h : n=77 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup79).trans stats79
              · by_cases hl : n<79
                · have h : n=78 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup80).trans stats80
                · have h : n=79 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup81).trans stats81
          · by_cases hl : n<83
            · by_cases hl : n<81
              · have h : n=80 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup82).trans stats82
              · by_cases hl : n<82
                · have h : n=81 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup83).trans stats83
                · have h : n=82 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup84).trans stats84
            · by_cases hl : n<84
              · have h : n=83 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup85).trans stats85
              · by_cases hl : n<85
                · have h : n=84 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup86).trans stats86
                · have h : n=85 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup87).trans stats87
        · by_cases hl : n<92
          · by_cases hl : n<89
            · by_cases hl : n<87
              · have h : n=86 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup88).trans stats88
              · by_cases hl : n<88
                · have h : n=87 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup89).trans stats89
                · have h : n=88 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup90).trans stats90
            · by_cases hl : n<90
              · have h : n=89 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup91).trans stats91
              · by_cases hl : n<91
                · have h : n=90 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup92).trans stats92
                · have h : n=91 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup93).trans stats93
          · by_cases hl : n<95
            · by_cases hl : n<93
              · have h : n=92 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup94).trans stats94
              · by_cases hl : n<94
                · have h : n=93 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup95).trans stats95
                · have h : n=94 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup96).trans stats96
            · by_cases hl : n<97
              · by_cases hl : n<96
                · have h : n=95 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup97).trans stats97
                · have h : n=96 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup98).trans stats98
              · by_cases hl : n<98
                · have h : n=97 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup99).trans stats99
                · have h : n=98 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup100).trans stats100
  · by_cases hl : n<148
    · by_cases hl : n<123
      · by_cases hl : n<111
        · by_cases hl : n<105
          · by_cases hl : n<102
            · by_cases hl : n<100
              · have h : n=99 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup101).trans stats101
              · by_cases hl : n<101
                · have h : n=100 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup102).trans stats102
                · have h : n=101 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup103).trans stats103
            · by_cases hl : n<103
              · have h : n=102 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup104).trans stats104
              · by_cases hl : n<104
                · have h : n=103 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup105).trans stats105
                · have h : n=104 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup106).trans stats106
          · by_cases hl : n<108
            · by_cases hl : n<106
              · have h : n=105 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup107).trans stats107
              · by_cases hl : n<107
                · have h : n=106 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup108).trans stats108
                · have h : n=107 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup109).trans stats109
            · by_cases hl : n<109
              · have h : n=108 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup110).trans stats110
              · by_cases hl : n<110
                · have h : n=109 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup111).trans stats111
                · have h : n=110 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup112).trans stats112
        · by_cases hl : n<117
          · by_cases hl : n<114
            · by_cases hl : n<112
              · have h : n=111 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup113).trans stats113
              · by_cases hl : n<113
                · have h : n=112 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup114).trans stats114
                · have h : n=113 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup115).trans stats115
            · by_cases hl : n<115
              · have h : n=114 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup116).trans stats116
              · by_cases hl : n<116
                · have h : n=115 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup117).trans stats117
                · have h : n=116 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup118).trans stats118
          · by_cases hl : n<120
            · by_cases hl : n<118
              · have h : n=117 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup119).trans stats119
              · by_cases hl : n<119
                · have h : n=118 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup120).trans stats120
                · have h : n=119 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup121).trans stats121
            · by_cases hl : n<121
              · have h : n=120 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup122).trans stats122
              · by_cases hl : n<122
                · have h : n=121 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup123).trans stats123
                · have h : n=122 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup124).trans stats124
      · by_cases hl : n<135
        · by_cases hl : n<129
          · by_cases hl : n<126
            · by_cases hl : n<124
              · have h : n=123 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup125).trans stats125
              · by_cases hl : n<125
                · have h : n=124 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup126).trans stats126
                · have h : n=125 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup127).trans stats127
            · by_cases hl : n<127
              · have h : n=126 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup128).trans stats128
              · by_cases hl : n<128
                · have h : n=127 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup129).trans stats129
                · have h : n=128 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup130).trans stats130
          · by_cases hl : n<132
            · by_cases hl : n<130
              · have h : n=129 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup131).trans stats131
              · by_cases hl : n<131
                · have h : n=130 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup132).trans stats132
                · have h : n=131 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup133).trans stats133
            · by_cases hl : n<133
              · have h : n=132 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup134).trans stats134
              · by_cases hl : n<134
                · have h : n=133 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup135).trans stats135
                · have h : n=134 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup136).trans stats136
        · by_cases hl : n<141
          · by_cases hl : n<138
            · by_cases hl : n<136
              · have h : n=135 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup137).trans stats137
              · by_cases hl : n<137
                · have h : n=136 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup138).trans stats138
                · have h : n=137 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup139).trans stats139
            · by_cases hl : n<139
              · have h : n=138 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup140).trans stats140
              · by_cases hl : n<140
                · have h : n=139 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup141).trans stats141
                · have h : n=140 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup142).trans stats142
          · by_cases hl : n<144
            · by_cases hl : n<142
              · have h : n=141 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup143).trans stats143
              · by_cases hl : n<143
                · have h : n=142 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup144).trans stats144
                · have h : n=143 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup145).trans stats145
            · by_cases hl : n<146
              · by_cases hl : n<145
                · have h : n=144 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup146).trans stats146
                · have h : n=145 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup147).trans stats147
              · by_cases hl : n<147
                · have h : n=146 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup148).trans stats148
                · have h : n=147 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup149).trans stats149
    · by_cases hl : n<173
      · by_cases hl : n<160
        · by_cases hl : n<154
          · by_cases hl : n<151
            · by_cases hl : n<149
              · have h : n=148 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup150).trans stats150
              · by_cases hl : n<150
                · have h : n=149 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup151).trans stats151
                · have h : n=150 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup152).trans stats152
            · by_cases hl : n<152
              · have h : n=151 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup153).trans stats153
              · by_cases hl : n<153
                · have h : n=152 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup154).trans stats154
                · have h : n=153 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup155).trans stats155
          · by_cases hl : n<157
            · by_cases hl : n<155
              · have h : n=154 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup156).trans stats156
              · by_cases hl : n<156
                · have h : n=155 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup157).trans stats157
                · have h : n=156 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup158).trans stats158
            · by_cases hl : n<158
              · have h : n=157 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup159).trans stats159
              · by_cases hl : n<159
                · have h : n=158 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup160).trans stats160
                · have h : n=159 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup161).trans stats161
        · by_cases hl : n<166
          · by_cases hl : n<163
            · by_cases hl : n<161
              · have h : n=160 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup162).trans stats162
              · by_cases hl : n<162
                · have h : n=161 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup163).trans stats163
                · have h : n=162 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup164).trans stats164
            · by_cases hl : n<164
              · have h : n=163 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup165).trans stats165
              · by_cases hl : n<165
                · have h : n=164 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup166).trans stats166
                · have h : n=165 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup167).trans stats167
          · by_cases hl : n<169
            · by_cases hl : n<167
              · have h : n=166 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup168).trans stats168
              · by_cases hl : n<168
                · have h : n=167 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup169).trans stats169
                · have h : n=168 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup170).trans stats170
            · by_cases hl : n<171
              · by_cases hl : n<170
                · have h : n=169 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup171).trans stats171
                · have h : n=170 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup172).trans stats172
              · by_cases hl : n<172
                · have h : n=171 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup173).trans stats173
                · have h : n=172 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup174).trans stats174
      · by_cases hl : n<185
        · by_cases hl : n<179
          · by_cases hl : n<176
            · by_cases hl : n<174
              · have h : n=173 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup175).trans stats175
              · by_cases hl : n<175
                · have h : n=174 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup176).trans stats176
                · have h : n=175 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup177).trans stats177
            · by_cases hl : n<177
              · have h : n=176 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup178).trans stats178
              · by_cases hl : n<178
                · have h : n=177 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup179).trans stats179
                · have h : n=178 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup180).trans stats180
          · by_cases hl : n<182
            · by_cases hl : n<180
              · have h : n=179 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup181).trans stats181
              · by_cases hl : n<181
                · have h : n=180 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup182).trans stats182
                · have h : n=181 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup183).trans stats183
            · by_cases hl : n<183
              · have h : n=182 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup184).trans stats184
              · by_cases hl : n<184
                · have h : n=183 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup185).trans stats185
                · have h : n=184 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup186).trans stats186
        · by_cases hl : n<191
          · by_cases hl : n<188
            · by_cases hl : n<186
              · have h : n=185 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup187).trans stats187
              · by_cases hl : n<187
                · have h : n=186 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup188).trans stats188
                · have h : n=187 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup189).trans stats189
            · by_cases hl : n<189
              · have h : n=188 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup190).trans stats190
              · by_cases hl : n<190
                · have h : n=189 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup191).trans stats191
                · have h : n=190 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup192).trans stats192
          · by_cases hl : n<194
            · by_cases hl : n<192
              · have h : n=191 := by omega
                subst n
                simp only [Nat.reduceAdd]
                exact (congrArg (chunks 15 0) lookup193).trans stats193
              · by_cases hl : n<193
                · have h : n=192 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup194).trans stats194
                · have h : n=193 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup195).trans stats195
            · by_cases hl : n<196
              · by_cases hl : n<195
                · have h : n=194 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup196).trans stats196
                · have h : n=195 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup197).trans stats197
              · by_cases hl : n<197
                · have h : n=196 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup198).trans stats198
                · have h : n=197 := by omega
                  subst n
                  simp only [Nat.reduceAdd]
                  exact (congrArg (chunks 15 0) lookup199).trans stats199
end Research.CatalanGap
