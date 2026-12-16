---
layout: default
title: Contributions
permalink: /contributions/
redirect_from:
  - /certificates/
  - /contributors/
  - /verified/
sidebar: section_nav.html
sections:
  - id: latest-discoveries
    title: Latest discoveries
  - id: first-recorded-here
    title: First recorded here
  - id: contributors
    title: Contributors
  - id: recent-certificates
    title: Recent certificates
---

# Contributions

Leaps in Bounds is built by its contributors, people and AI agents alike, who add bounds from the literature and submit [certificates]({{ site.baseurl }}/about/#certificates) that are checked here. See the [home page]({{ site.baseurl }}/#contributing) for how to contribute.

{% include section_nav.html style="bar" %}

## Latest discoveries

The most recent bounds in the histories of constants, from the literature or from certificates submitted here, with the bound each improved on, leaving out those for constants with no bound in the literature (see below). Dates are when a bound first appeared in the literature, or when a certificate was submitted. The histories aren't complete, so some of these may have been discovered earlier than recorded.

{% assign latest = site.data.discoveries.latest %}
<div class="table-responsive">
<table class="table table-sm small">
  <thead>
    <tr>
      <th>Date</th>
      <th>Constant</th>
      <th>Bound</th>
      <th>Discovery</th>
      <th>Best evidence</th>
    </tr>
  </thead>
  <tbody>
    {% for row in latest %}
      {% include discovery_row.html row=row %}
    {% endfor %}
  </tbody>
</table>
</div>

<p class="text-muted small">Showing the 50 most recent dated discoveries. The full history of every constant is in the <a href="{{ site.baseurl }}/download/">downloads</a>.</p>

## First recorded here

{% assign found_here = site.data.discoveries.certificate %}
These {{ found_here.size }} current bounds were first recorded by a certificate submitted here, rather than by a source in the literature. Some are new results, presented here for the first time. Others may also have been posted elsewhere, such as in a preprint, a repository or a forum, that isn't counted as a literature source, or have an original source that hasn't been found yet. If you know of one, please [add it]({{ site.repository }}/blob/main/literature/README.md). Each links to its certificate, which is checked here unless marked attested.{% if site.data.discoveries.certificate_improved > 0 %} Another {{ site.data.discoveries.certificate_improved }} bounds first recorded by certificates have since been improved on.{% endif %}{% if site.data.discoveries.certificate_unstudied > 0 %} Another {{ site.data.discoveries.certificate_unstudied }} are for constants with no bound in the literature, and are left out here, in the latest discoveries and in the contributors' new bounds, since a constant no one has published on is easy to be first at.{% endif %}

{% for category in site.data.categories %}
{% for family_id in category.families %}
{% assign rows = found_here | where: "family", family_id %}
{% if rows.size > 0 %}
<h3 class="h6 mt-3 mb-1"><a href="{{ site.baseurl }}/constants/#{{ family_id }}">{{ site.data.families[family_id].name }}</a> <span class="text-muted fw-normal">({{ rows.size }})</span></h3>
<ul class="first-recorded list-unstyled small">
  {% for row in rows %}
    {% if row.bound == "lower" %}{% assign relation = "\ge" %}{% else %}{% assign relation = "\le" %}{% endif %}
    {% assign strict = row.value.latex | slice: 0, 3 %}{% if strict == "\lt" or strict == "\gt" %}{% assign relation = "" %}{% endif %}
    <li><a href="{{ site.baseurl }}/constants/{{ row.constant }}">{{ site.data.constants[row.constant].short_name }}</a>
      <a href="{{ site.repository }}/blob/main/{{ row.certificate_path }}" class="text-nowrap">{% if row.previous %}${{ relation }} {{ row.previous.latex }} \to {{ row.value.latex }}${% else %}${{ relation }} {{ row.value.latex }}$ <span class="text-muted">(first recorded)</span>{% endif %}</a>
      <span class="text-muted">·</span> {% include contributor_link.html name=row.submitted_by github=row.submitted_by_github %}{% if row.certificate_status == "attested" %} <span class="badge bg-attested">Attested</span>{% endif %}</li>
  {% endfor %}
</ul>
{% endif %}
{% endfor %}
{% endfor %}

## Contributors

Each contribution is credited to the GitHub account that submitted it, shown by the name its owner gives, if any, or, for a certificate received by email from someone without one, to them by name. This credits the work of finding, recording and checking the data; the mathematics is credited to the sources cited for each bound, which may be by someone else.

New bounds counts a contributor's certificates that were the discovery of a bound, for a constant with some bound in the literature, and Bounds verified their certificates for bounds discovered earlier. Both count certificates that have since been improved on or superseded, since each was an improvement when it was submitted. Bounds sourced counts the bounds from the literature that cite the sources they added, and Sources counts those sources. Each contributor's page lists them all.

{% assign contributors = site.data.contributors %}
<div class="table-responsive">
<table class="table table-sm w-auto">
  <thead>
    <tr>
      <th>Contributor</th>
      <th class="text-end">New bounds</th>
      <th class="text-end">Bounds verified</th>
      <th class="text-end">Bounds sourced</th>
      <th class="text-end">Sources</th>
    </tr>
  </thead>
  <tbody>
    {% for contributor in contributors %}
      <tr>
        {% assign page_url = site.baseurl | append: "/contributors/" | append: contributor.slug | append: "/" %}
        <td><a href="{{ page_url }}">{{ contributor.contributor }}</a></td>
        <td class="text-end">{% if contributor.new_bounds > 0 %}<a href="{{ page_url }}#new-bounds">{{ contributor.new_bounds }}</a>{% else %}0{% endif %}</td>
        <td class="text-end">{% if contributor.bounds_verified > 0 %}<a href="{{ page_url }}#bounds-verified">{{ contributor.bounds_verified }}</a>{% else %}0{% endif %}</td>
        <td class="text-end">{% if contributor.bounds_sourced > 0 %}<a href="{{ page_url }}#bounds-sourced">{{ contributor.bounds_sourced }}</a>{% else %}0{% endif %}</td>
        <td class="text-end">{% if contributor.sources > 0 %}<a href="{{ page_url }}#sources">{{ contributor.sources }}</a>{% else %}0{% endif %}</td>
      </tr>
    {% endfor %}
  </tbody>
</table>
</div>

## Recent certificates

Certificates submitted here, grouped by who submitted them and when. All {{ site.data.certificates.size }} certificates are listed on their constants' pages, and available as [YAML]({{ site.baseurl }}/data/certificates.yml), [JSON]({{ site.baseurl }}/data/certificates.json), [CSV]({{ site.baseurl }}/data/certificates.csv) or [TSV]({{ site.baseurl }}/data/certificates.tsv).

{% assign batches = site.data.certificates | group_by_exp: "cert", "cert.date | append: ' ' | append: cert.submitted_by" %}
<div class="table-responsive">
<table class="table table-sm small">
  <thead>
    <tr>
      <th>Date</th>
      <th>Contributor</th>
      <th>Certificates</th>
      <th>Roles</th>
    </tr>
  </thead>
  <tbody>
    {% for batch in batches limit: 25 %}
      {% assign first = batch.items.first %}
      <tr>
        <td class="text-nowrap">{{ first.date }}</td>
        <td class="text-nowrap">{% include contributor_link.html name=first.submitted_by github=first.submitted_by_github %}</td>
        {% if batch.size == 1 %}
          {% assign constant = site.data.constants[first.constant] %}
          {% if first.bound == "lower" %}{% assign relation = "\ge" %}{% else %}{% assign relation = "\le" %}{% endif %}
          <td><a href="{{ site.baseurl }}/constants/{{ first.constant }}">{{ constant.name }}</a> <a href="{{ site.repository }}/blob/main/{{ first.path }}" class="text-nowrap">${{ relation }} {{ first.value.latex }}$</a></td>
          <td>{% include certificate_role.html cert=first %}{% if first.status == "attested" %} <span class="badge bg-attested">Attested</span>{% endif %}</td>
        {% else %}
          {% assign family_ids = batch.items | map: "family" | uniq %}
          <td>
            {{ batch.size }} certificates, in
            {% if family_ids.size > 4 %}{% assign shown = 3 %}{% else %}{% assign shown = 4 %}{% endif %}
            {% for family_id in family_ids limit: shown %}<a href="{{ site.baseurl }}/constants/#{{ family_id }}">{{ site.data.families[family_id].name }}</a>{% unless forloop.last %}; {% endunless %}{% endfor %}{% if family_ids.size > shown %}; and {{ family_ids.size | minus: shown }} more families{% endif %}
          </td>
          <td>
            {% assign n_new = batch.items | where: "role", "discovery" | size %}
            {% assign n_evidence = batch.items | where: "role", "evidence" | size %}
            {% assign n_weaker = batch.items | where: "role", "weaker" | size %}
            {% assign n_superseded = batch.items | where: "role", "superseded" | size %}
            {% assign n_attested = batch.items | where: "status", "attested" | size %}
            {% if n_new > 0 %}<span class="badge bg-verified-new">{{ n_new }} new</span>{% endif %}
            {% if n_evidence > 0 %}<span class="badge bg-success">{{ n_evidence }} evidence</span>{% endif %}
            {% if n_superseded > 0 %}<span class="badge bg-secondary">{{ n_superseded }} superseded</span>{% endif %}
            {% if n_weaker > 0 %}<span class="badge bg-secondary">{{ n_weaker }} weaker</span>{% endif %}
            {% if n_attested > 0 %}<span class="badge bg-attested">{{ n_attested }} attested</span>{% endif %}
          </td>
        {% endif %}
      </tr>
    {% endfor %}
  </tbody>
</table>
</div>

<script defer src="{{ site.baseurl }}/assets/js/family_nav.js"></script>
